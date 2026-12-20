#!/usr/bin/env python3
"""Capture the hosted Omega compiler and optionally run the Epsilon bootstrap compiler.

This adapter orders exact files and explicit package edges. It performs no
Omega parsing, import rewriting, interpretation or code generation. Build
acquisition/provider admission is outside this separately supplied source set.
"""
import argparse
import ast
import hashlib
import json
import os
import re
import stat
from pathlib import Path, PurePosixPath
import struct
import subprocess
import tempfile
import time

try:
    from . import deployment_origins
except ImportError:
    import deployment_origins

owned_directory = deployment_origins.owned_directory

ROOT = Path(__file__).resolve().parents[3]
# Explicit inputs for the product in source/application/build.omg. The adapter
# records the Build files separately; it does not execute them or grant reach.
CLI_PACKAGES = (
    ('omega', 'source/application', 0),
    ('application_source_to_native', 'source/application/project_build/source_to_native', 0),
    ('application_test_groups', 'source/application/project_build/test_groups', 0),
    ('build_entry', 'source/application/project_build/entry', 0),
    ('omega_source', 'source/subsystems/source', 0),
    ('compiler_hash_table', 'source/subsystems/compiler/foundation/hash-table', 0),
    ('compiler_foundation', 'source/subsystems/compiler/foundation', 0),
    ('compiler_checked_output', 'source/subsystems/compiler/foundation/checked-output', 0),
    ('compiler_build', 'source/subsystems/compiler/build', 0),
    ('compiler_build_manifest_planner', 'source/subsystems/compiler/build/manifest-planner', 0),
    ('psi_target_layouts', 'source/subsystems/compiler/psi/execution-inputs/target-layouts', 0),
    ('build_time_evaluation', 'source/subsystems/compiler/build/build-time', 0),
    ('build_evaluation_activation', 'source/subsystems/compiler/build/evaluation/activation', 0),
    ('build_evaluation_admission', 'source/subsystems/compiler/build/evaluation/admission', 0),
    ('compiler_build_consent', 'source/subsystems/compiler/build/evaluation/authority/consent', 0),
    ('build_filesystem_authority', 'source/subsystems/compiler/build/evaluation/authority/filesystem', 0),
    ('build_program_launch', 'source/subsystems/compiler/build/evaluation/authority/program', 0),
    ('build_host_native_bindings', 'source/subsystems/compiler/build/evaluation/host/bindings/native-bindings', 0),
    ('build_evaluation_host_product_queries', 'source/subsystems/compiler/build/evaluation/host/bindings/product-queries', 0),
    ('build_evaluation_host_test_groups', 'source/subsystems/compiler/build/evaluation/host/bindings/test-groups', 0),
    ('build_host_requests', 'source/subsystems/compiler/build/evaluation/host/requests', 0),
    ('build_evaluation_host_results', 'source/subsystems/compiler/build/evaluation/host/results', 0),
    ('build_evaluation_result', 'source/subsystems/compiler/build/evaluation/result', 0),
    ('build_inputs_build_execution_inputs', 'source/subsystems/compiler/build/inputs/build_execution/build-execution-inputs', 0),
    ('compiler_build_inputs_build_observations', 'source/subsystems/compiler/build/inputs/build_execution/build-observations', 0),
    ('compiler_build_inputs_build_value', 'source/subsystems/compiler/build/inputs/build_execution/build-value', 0),
    ('build_inputs', 'source/subsystems/compiler/build/inputs', 0),
    ('build_inputs_completed_outputs', 'source/subsystems/compiler/build/inputs/build_execution/completed-outputs', 0),
    ('build_inputs_filesystem_runtime', 'source/subsystems/compiler/build/inputs/build_execution/filesystem-runtime', 0),
    ('build_inputs_filesystem_scope', 'source/subsystems/compiler/build/inputs/build_execution/filesystem-scope', 0),
    ('build_inputs_import_resolution', 'source/subsystems/compiler/build/inputs/source/import-resolution', 0),
    ('build_inputs_logical_inventory_and_assembly', 'source/subsystems/compiler/build/inputs/source/logical-inventory-and-assembly', 0),
    ('output_custody_and_obligations', 'source/subsystems/compiler/build/inputs/build_execution/output-custody-and-obligations', 0),
    ('build_inputs_package_bundled_record', 'source/subsystems/compiler/build/inputs/package/bundled-record', 0),
    ('build_inputs_package_compilation_inputs', 'source/subsystems/compiler/build/inputs/package/compilation-inputs', 0),
    ('build_inputs_package_selection_and_generated', 'source/subsystems/compiler/build/inputs/package/selection-and-generated', 0),
    ('build_package_entries_and_bindings', 'source/subsystems/compiler/build/inputs/package/entries-and-bindings', 0),
    ('build_inputs_product_queries', 'source/subsystems/compiler/build/inputs/build_execution/product-queries', 0),
    ('build_inputs_program_launch', 'source/subsystems/compiler/build/inputs/build_execution/program-launch', 0),
    ('build_provider_identity_and_defaults', 'source/subsystems/compiler/build/inputs/package/provider-identity-and-defaults', 0),
    ('provider_and_native_bindings', 'source/subsystems/compiler/build/inputs/package/provider-and-native-bindings', 0),
    ('compiler_build_inputs_source_consumption', 'source/subsystems/compiler/build/inputs/source/source-consumption', 0),
    ('build_inputs_source_entry_and_canonical_fs', 'source/subsystems/compiler/build/inputs/source/source-entry-and-canonical-fs', 0),
    ('build_inputs_source_frontier_and_file_read', 'source/subsystems/compiler/build/inputs/source/source-frontier-and-file-read', 0),
    ('build_inputs_source_imports', 'source/subsystems/compiler/build/inputs/source/source-imports', 0),
    ('build_inputs_source_snapshot', 'source/subsystems/compiler/build/inputs/source/source-snapshot', 0),
    ('build_package_review', 'source/subsystems/compiler/build/planning/package-review', 0),
    ('build_planning_package_review_provider_review', 'source/subsystems/compiler/build/planning/package-review/provider-review', 0),
    ('build_planning_product', 'source/subsystems/compiler/build/planning/product', 0),
    ('build_registered_tests_observations', 'source/subsystems/compiler/build/planning/registered-tests', 0),
    ('build_planning_source', 'source/subsystems/compiler/build/planning/source', 0),
    ('compiler_project_build', 'source/subsystems/compiler/build/project-build', 0),
    ('compiler_project_build_driver', 'source/subsystems/compiler/build/project-build/driver', 0),
    ('build_provider_schema_method_validation', 'source/subsystems/compiler/build/providers/acceptance-and-validation', 0),
    ('compiler_build_providers', 'source/subsystems/compiler/build/providers', 0),
    ('build_provider_closure_recovery', 'source/subsystems/compiler/build/providers/closure-recovery', 0),
    ('build_providers_settled_roster', 'source/subsystems/compiler/build/providers/settled-roster', 0),
    ('product_publication', 'source/subsystems/compiler/build/publication', 0),
    ('compiler_build_settings', 'source/subsystems/compiler/build/settings', 0),
    ('compiler_psi', 'source/subsystems/compiler/psi', 0),
    ('psi_proof_admission', 'source/subsystems/compiler/psi/semantics/proofs/bounded', 0),
    ('psi_semantics_access_lifecycles', 'source/subsystems/compiler/psi/semantics/access/lifecycles', 0),
    ('access_referent', 'source/subsystems/compiler/psi/semantics/access/referent', 0),
    ('psi_semantics_byte_operations', 'source/subsystems/compiler/psi/semantics/scalars/byte-operations', 0),
    ('callable_reachable', 'source/subsystems/compiler/psi/semantics/invocations/calls/callable-reachable', 0),
    ('psi_semantics_logical_providers', 'source/subsystems/compiler/psi/semantics/supply/logical-providers', 0),
    ('psi_semantics_membership_presentations', 'source/subsystems/compiler/psi/semantics/descriptors/membership-presentations', 0),
    ('psi_semantics_proof_bearing_scalar', 'source/subsystems/compiler/psi/semantics/scalars/proof-bearing-scalar', 0),
    ('psi_semantics_structural_projections', 'source/subsystems/compiler/psi/semantics/structural/projections', 0),
    ('terminal_work', 'source/subsystems/compiler/psi/semantics/work', 0),
    ('psi_access_capabilities', 'source/subsystems/compiler/psi/access/capabilities', 0),
    ('psi_validated_placements', 'source/subsystems/compiler/psi/access/validated-placements', 0),
    ('psi_artifact_authorization', 'source/subsystems/compiler/psi/artifact/authorization', 0),
    ('psi_callable_encoding_catalogs', 'source/subsystems/compiler/psi/artifact/callable-encoding/catalogs', 0),
    ('psi_callable_encoding_evidence_signatures', 'source/subsystems/compiler/psi/artifact/callable-encoding/evidence_and_signatures', 0),
    ('psi_callable_encoding_reach_and_proof_declarations', 'source/subsystems/compiler/psi/artifact/callable-encoding/reach_and_proof_declarations', 0),
    ('psi_declaration_encoding_order_and_domains', 'source/subsystems/compiler/psi/artifact/declaration-encoding/terms/order_and_domains', 0),
    ('psi_declaration_encoding_term_tables_and_access', 'source/subsystems/compiler/psi/artifact/declaration-encoding/terms/term_tables_and_access', 0),
    ('psi_wire_assembly_exit', 'source/subsystems/compiler/psi/artifact/wire/codecs/machines/assembly_exit', 0),
    ('psi_wire_atomic_operations', 'source/subsystems/compiler/psi/artifact/wire/codecs/storage/atomic_operations', 0),
    ('psi_wire_block_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/machines/block_wire', 0),
    ('psi_wire_boundary_application_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/calls/boundary_application_wire', 0),
    ('psi_wire_byte_sequences', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/values/byte_sequences', 0),
    ('psi_wire_call_foundations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/calls/call_foundations', 0),
    ('psi_wire_call_operations', 'source/subsystems/compiler/psi/artifact/wire/codecs/calls/call_operations', 0),
    ('psi_wire_callable_contracts', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/calls/callable_contracts', 0),
    ('psi_wire_calling_signatures', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/calls/calling_signatures', 0),
    ('psi_wire_canonical_order', 'source/subsystems/compiler/psi/artifact/wire/semantic_module/canonical_order', 0),
    ('psi_wire_case_path_foundations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/values/case_path_foundations', 0),
    ('psi_wire_contract_forms', 'source/subsystems/compiler/psi/artifact/wire/contract_forms/calls/contract_forms', 0),
    ('psi_wire_element_views', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/storage/element_views', 0),
    ('psi_wire_external_provider_wire', 'source/subsystems/compiler/psi/artifact/wire/semantic_module/providers/external_provider_wire', 0),
    ('psi_wire_identity_formations', 'source/subsystems/compiler/psi/artifact/wire/verification/values/identity_formations', 0),
    ('psi_wire_machine_foundations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/machines/machine_foundations', 0),
    ('psi_wire_machine_wire', 'source/subsystems/compiler/psi/artifact/wire/semantic_module/machines/machine_wire', 0),
    ('psi_wire_module_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/values/module_wire', 0),
    ('psi_wire_native_layouts', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/declarations/native_layouts', 0),
    ('psi_wire_obligation_evidence', 'source/subsystems/compiler/psi/artifact/wire/verification/proofs/obligation_evidence', 0),
    ('psi_wire_opaque_representations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/values/opaque_representations', 0),
    ('psi_wire_operation_validation', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/machines/operation_validation', 0),
    ('psi_wire_proof_params_and_borrows', 'source/subsystems/compiler/psi/artifact/wire/codecs/proofs/proof_params_and_borrows', 0),
    ('psi_wire_proof_scope_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/proofs/proof_scope_wire', 0),
    ('psi_wire_provider_candidate_wire', 'source/subsystems/compiler/psi/artifact/wire/semantic_module/providers/provider_candidate_wire', 0),
    ('psi_wire_scalar_applications', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/scalars/applications', 0),
    ('psi_wire_scalar_boundary_contracts', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/calls/boundary_contracts', 0),
    ('psi_wire_scalar_condition_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/scalars/condition_wire', 0),
    ('psi_wire_scalar_fields', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/scalars/fields', 0),
    ('psi_wire_scalar_observations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/scalars/observations', 0),
    ('psi_wire_scalar_predicate_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/scalars/predicate_wire', 0),
    ('psi_wire_service_schema_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/providers/service_schema_wire', 0),
    ('psi_wire_storage_foundations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/storage/storage_foundations', 0),
    ('psi_wire_storage_operations', 'source/subsystems/compiler/psi/artifact/wire/codecs/storage/storage_operations', 0),
    ('psi_wire_structural_field_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/structural/field_wire', 0),
    ('psi_wire_structural_fields', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/structural/fields', 0),
    ('psi_wire_structural_place_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/structural/place_wire', 0),
    ('psi_wire_structural_result_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/structural/result_wire', 0),
    ('psi_wire_structural_signature_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/structural/signature_wire', 0),
    ('psi_wire_structural_transfers', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/structural/transfers', 0),
    ('psi_wire_structural_type_foundations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/structural/type_foundations', 0),
    ('psi_wire_structural_type_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/structural/type_wire', 0),
    ('psi_wire_suspension_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/machines/suspension_wire', 0),
    ('psi_wire_terminator_wire', 'source/subsystems/compiler/psi/artifact/wire/codecs/machines/terminator_wire', 0),
    ('psi_wire_theorem_citations', 'source/subsystems/compiler/psi/artifact/wire/verification/proofs/theorem_citations', 0),
    ('psi_wire_unoptimized_behavior', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/declarations/unoptimized_behavior', 0),
    ('psi_wire_value_foundations', 'source/subsystems/compiler/psi/artifact/wire/foundation_validation/values/value_foundations', 0),
    ('psi_execution', 'source/subsystems/compiler/psi/execution', 0),
    ('psi_application_identity_const_and_framing', 'source/subsystems/compiler/psi/identities/applications/const_and_framing', 0),
    ('psi_application_identity_display_and_package_apps', 'source/subsystems/compiler/psi/identities/applications/display_and_package_apps', 0),
    ('psi_application_identity_type_identity_grammar', 'source/subsystems/compiler/psi/identities/applications/type_identity_grammar', 0),
    ('psi_application_identity_type_identity_index', 'source/subsystems/compiler/psi/identities/applications/type_identity_index', 0),
    ('psi_identities_table', 'source/subsystems/compiler/psi/identities/table', 0),
    ('psi_interfaces_boundary_machines', 'source/subsystems/compiler/psi/interfaces/boundary-machines', 0),
    ('psi_interfaces_service_contracts', 'source/subsystems/compiler/psi/interfaces/service-contracts', 0),
    ('psi_service_surface', 'source/subsystems/compiler/psi/interfaces/service-surface', 0),
    ('psi_layouts_native_layouts', 'source/subsystems/compiler/psi/layouts/native-layouts', 0),
    ('psi_layouts_overlays', 'source/subsystems/compiler/psi/layouts/overlays', 0),
    ('psi_machines_core', 'source/subsystems/compiler/psi/machines/core', 0),
    ('psi_machine_operations', 'source/subsystems/compiler/psi/machines/operations', 0),
    ('psi_machine_primitives', 'source/subsystems/compiler/psi/machines/primitives', 0),
    ('psi_proofs_evidence', 'source/subsystems/compiler/psi/proofs/evidence', 0),
    ('psi_proof_evidence', 'source/subsystems/compiler/psi/proofs/proof_evidence', 0),
    ('psi_scalars', 'source/subsystems/compiler/psi/scalars', 0),
    ('psi_types_portable_propositions', 'source/subsystems/compiler/psi/types/portable-propositions', 0),
    ('psi_types_qualifications', 'source/subsystems/compiler/psi/types/qualifications', 0),
    ('psi_types_values', 'source/subsystems/compiler/psi/types/values', 0),
    ('compiler_compile_time_fixed_layouts_reflection', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/reflection', 0),
    ('compiler_compile_time_fixed_layouts_schema', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/schema', 0),
    ('compiler_source_to_psi', 'source/subsystems/compiler/source-to-psi', 0),
    ('checked_program_to_psi', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi', 0),
    ('stage07_accepted_production', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/production/accepted', 0),
    ('stage07_build_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build/bindings', 0),
    ('stage07_build_companions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build/companions', 0),
    ('stage07_build_custody', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build/custody', 0),
    ('stage07_package_callables', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/selection_publication/package_callables', 0),
    ('stage07_package_review', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/package_review', 0),
    ('stage07_production_and_build', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/production/production_and_build', 0),
    ('stage07_provider_supply', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/provider_supply', 0),
    ('stage07_publication_build_companions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build/publication_companions', 0),
    ('stage07_publication_package_review', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/publication_package_review', 0),
    ('stage07_publication_provider_supply', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/provider_supply/publication', 0),
    ('stage07_publication_selection_questions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/selection_publication/publication_questions', 0),
    ('stage07_selection_publication', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/selection_publication', 0),
    ('stage07_selection_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/selection_publication/declarations', 0),
    ('stage07_selection_questions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/selection_publication/questions', 0),
    ('stage07_source', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source', 0),
    ('stage07_source_selections', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source/selections', 0),
    ('compiler_build_model', 'source/subsystems/compiler/build/model', 0),
    ('source_to_psi_compile_time_invocations', 'source/subsystems/compiler/source-to-psi/compile_time_invocations', 0),
    ('typed_trees_boundary_and_numeric_declarations', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/definitions/boundary_and_numeric_declarations', 0),
    ('typed_trees_native_locators_and_expression_spans', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/expressions/native_locators_and_expression_spans', 0),
    ('typed_trees_primitive_operators_and_visibility', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/expressions/operators/primitive_operators_and_visibility', 0),
    ('typed_trees_region_scopes_and_projection', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/storage/region_scopes_and_projection', 0),
    ('typed_trees_selection_and_scoped_occurrences', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/selection/selection_and_scoped_occurrences', 0),
    ('typed_trees_static_operand_binding', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/expressions/operands/static_operand_binding', 0),
    ('typed_trees_type_system_indices', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/type_records/type_system_indices', 0),
    ('compiler_compile_time_calls_arguments', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/arguments', 0),
    ('compiler_compile_time_calls_execution', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/execution', 0),
    ('compiler_compile_time_calls_program', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/program', 0),
    ('compiler_compile_time_calls_round_callers', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/round_callers', 0),
    ('compiler_compile_time_calls_schema_input', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/schema_input', 0),
    ('compiler_compile_time_calls_source_selection', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/source_selection', 0),
    ('compiler_compile_time_calls_typed_call', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/calls/typed_call', 0),
    ('compiler_compile_time_candidates_and_scopes', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/candidates_and_scopes', 0),
    ('compiler_compile_time_constants_arguments', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/constants/arguments', 0),
    ('compiler_compile_time_constants_initializers', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/constants/initializers', 0),
    ('compiler_compile_time_constants_providers', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/constants/providers', 0),
    ('compiler_compile_time_constants_validation', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/constants/validation', 0),
    ('compiler_compile_time_demand_order', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/demand_order', 0),
    ('compiler_compile_time_demanded_values', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/demanded_values', 0),
    ('source_to_psi_demands_and_frontier', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/demands_and_frontier', 0),
    ('source_to_psi_domain_access_plans', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/domain_access_plans', 0),
    ('compiler_compile_time_fixed_layouts_inventory', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/inventory', 0),
    ('compiler_compile_time_fixed_layouts_placements', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/placements', 0),
    ('compiler_compile_time_fixed_layouts_recasts', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/recasts', 0),
    ('compiler_compile_time_fixed_layouts_tagged', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/tagged', 0),
    ('compiler_compile_time_fixed_layouts_validation', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/validation', 0),
    ('checked_program', 'source/subsystems/compiler/source-to-psi/representations/checked-program', 0),
    ('lowered_program_names', 'source/subsystems/compiler/source-to-psi/representations/lowered-program', 0),
    ('lowered_program_call_closure_and_providers', 'source/subsystems/compiler/source-to-psi/representations/lowered-program/control_flow/call_closure_and_providers', 0),
    ('lowered_program_contracts_and_math', 'source/subsystems/compiler/source-to-psi/representations/lowered-program/proofs/contracts_and_math', 0),
    ('lowered_program_width_inventory', 'source/subsystems/compiler/source-to-psi/representations/lowered-program/values/width_inventory', 0),
    ('prepared_source', 'source/subsystems/compiler/source-to-psi/representations/prepared-source', 0),
    ('bundled_declarations', 'source/subsystems/compiler/source-to-psi/representations/source-files/bundled-declarations', 0),
    ('source_declarations', 'source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/declarations', 0),
    ('symbol_resolved_trees_lookup_and_source_queries', 'source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/lookup_and_source_queries', 0),
    ('symbol_resolved_trees_source_inputs', 'source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/source_inputs', 0),
    ('symbol_table', 'source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table', 0),
    ('syntax_trees_display_and_root_bindings', 'source/subsystems/compiler/source-to-psi/representations/syntax-trees/names/display_and_root_bindings', 0),
    ('source_files', 'source/subsystems/compiler/source-to-psi/representations/source-files', 0),
    ('compiler_build_inputs_core_artifact_store', 'source/subsystems/compiler/build/inputs/source/core-artifact-store', 0),
    ('omega_diagnostics', 'source/foundation/diagnostics', 0),
    ('compiler_driver_entry_targets_and_contracts', 'source/subsystems/compiler/source-to-psi/driver/compile_product/entries/entry_targets_and_contracts', 0),
    ('compiler_driver_parsed_files', 'source/subsystems/compiler/source-to-psi/driver/parse_source_batch/parsed_files', 0),
    ('compiler_driver_product_declarations', 'source/subsystems/compiler/source-to-psi/driver/compile_product/policy/product_declarations', 0),
    ('compiler_driver_rewrite_analysis', 'source/subsystems/compiler/source-to-psi/driver/rewrite_analysis', 0),
    ('compiler_driver_root_bindings_and_authored_defaults', 'source/subsystems/compiler/source-to-psi/driver/compile_product/policy/root_bindings_and_authored_defaults', 0),
    ('stage00_pull_stream', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens/pull_stream', 0),
    ('stage00_bitmask_index', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens/bitmask_index', 0),
    ('source_lexer_simd_masks', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens/simd_masks', 0),
    ('stage01_destructuring_and_local_data', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/patterns/destructuring_and_local_data', 0),
    ('stage01_nested_data_and_bodies', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/nested_data_and_bodies', 0),
    ('source_parser_patterns', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/patterns', 0),
    ('stage01_signature_clauses_and_facts', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/contracts/signature_clauses_and_facts', 0),
    ('stage01_unary_prefixes_and_constants', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/expressions/unary_prefixes_and_constants', 0),
    ('syntax_trees_to_symbol_resolved_trees', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees', 0),
    ('stage02_assembly', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declarations/assembly', 0),
    ('stage02_authored_selection_ledger', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections/authored_selection_ledger', 0),
    ('stage02_blocks_and_spelled_integers', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/blocks_and_spelled_integers', 0),
    ('stage02_body_expression_symbols', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/body_expression_symbols', 0),
    ('stage02_body_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/lowering/body_lowering', 0),
    ('stage02_call_selection_and_inference', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections/call_selection_and_inference', 0),
    ('stage02_clause_resolution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/clause_resolution', 0),
    ('stage02_conformance_blocks', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections/conformance_blocks', 0),
    ('stage02_constants_classification', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/constants/constants_classification', 0),
    ('stage02_constants_normalization', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/constants/constants_normalization', 0),
    ('stage02_constants_uses_and_selections', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/constants/constants_uses_and_selections', 0),
    ('stage02_declaration_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/lowering/declaration_lowering', 0),
    ('stage02_declaration_targets_and_domains', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/declaration_targets_and_domains', 0),
    ('stage02_declared_types', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declarations/declared_types', 0),
    ('stage02_deferred_bodies', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/deferred_bodies', 0),
    ('stage02_domain_and_token_selections', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections/domain_and_token_selections', 0),
    ('stage02_generic_data_substitution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declarations/generic_data_substitution', 0),
    ('stage02_machine_equations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declarations/machine_equations', 0),
    ('stage02_machine_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/lowering/machine_lowering', 0),
    ('stage02_names', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names', 0),
    ('stage02_namespace_resolution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/namespace_resolution', 0),
    ('stage02_namespace_validation', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/namespace_validation', 0),
    ('stage02_runtime_callables_and_predicates', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/runtime_callables_and_predicates', 0),
    ('stage02_selections', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections', 0),
    ('stage02_service_reaches_and_requirements', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections/service_reaches_and_requirements', 0),
    ('stage02_tables', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/tables', 0),
    ('stage02_top_level_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/top_level_declarations', 0),
    ('stage02_trait_defaults', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declarations/trait_defaults', 0),
    ('stage02_type_equations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declarations/type_equations', 0),
    ('stage02_type_reference_resolution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names/type_reference_resolution', 0),
    ('symbol_resolved_trees_to_typed_trees', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees', 0),
    ('typed_trees_to_prepared_typed_trees', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees', 0),
    ('stage03_access_borrow_factory', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/types/access_borrow_factory', 0),
    ('stage03_applied_callable_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/declarations/applied_callable_signatures', 0),
    ('stage03_constructor_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/expressions/constructor_applications', 0),
    ('stage03_contracts_and_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/declarations/contracts_and_signatures', 0),
    ('stage03_declarations_and_progress', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/lowerer', 0),
    ('domain_casts_and_queries', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/types/domain_casts_and_queries', 0),
    ('domain_constraints_and_aliases', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/types/domain_constraints_and_aliases', 0),
    ('exhaustiveness', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/patterns/exhaustiveness', 0),
    ('stage03_items_and_atomics', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/declarations/items_and_atomics', 0),
    ('stage03_local_types', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/statements', 0),
    ('stage03_package_escapes', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/expressions/package_escapes', 0),
    ('stage03_package_fields', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/declarations/package_fields', 0),
    ('stage03_package_openings', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/expressions/package_openings', 0),
    ('stage03_patterns', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/patterns', 0),
    ('stage03_selections', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/expressions/selections', 0),
    ('stage03_type_reference_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/types/type_reference_lowering', 0),
    ('stage03_typing_queries', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/types/typing_queries', 0),
    ('stage03_undeclared_type_names', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/types/undeclared_type_names', 0),
    ('stage04_applied_conformances', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/applied_conformances', 0),
    ('stage04_applied_implementation_args', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/applied_implementation_args', 0),
    ('stage04_call_sites', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/call_sites', 0),
    ('stage04_callable_binder', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/callable_binder', 0),
    ('stage04_defaults_interrupts_and_math', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/defaults_interrupts_and_math', 0),
    ('stage04_domain_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/domain_applications', 0),
    ('stage04_finite_families_core', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/finite-families', 0),
    ('stage04_mathematical_definitions', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/mathematical_definitions', 0),
    ('stage04_preparation_passes', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes', 0),
    ('stage04_provider_methods', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/provider_methods', 0),
    ('stage04_quotients_and_integer_families', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/quotients_and_integer_families', 0),
    ('stage04_reflection_targets', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/reflection_targets', 0),
    ('stage04_requirement_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/requirement_applications', 0),
    ('stage04_specialization_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/specialization_applications', 0),
    ('stage04_specialization_index', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/specialization_index', 0),
    ('stage04_template_copy_validation', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/template_copy_validation', 0),
    ('stage04_type_expression_sites', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/applications/type_expression_sites', 0),
    ('prepared_typed_trees_to_lowered_program', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program', 0),
    ('stage05_array_storage', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/storage/array_storage', 0),
    ('stage05_callables_and_abis', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/callables/callables_and_abis', 0),
    ('stage05_clauses_stratum_and_content', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/clauses/clauses_stratum_and_content', 0),
    ('stage05_lowering_components', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components', 0),
    ('stage05_lowering_core', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/core', 0),
    ('stage05_lower_conditions_content_joins', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower/conditions_content_joins', 0),
    ('stage05_machine_conformers', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components/machine_conformers', 0),
    ('stage05_machine_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components/machine_contracts', 0),
    ('stage05_machine_rows_and_witnesses', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components/machine_rows_and_witnesses', 0),
    ('stage05_machine_shape_and_components', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components/machine_shape_and_components', 0),
    ('stage05_place_overlap_and_waves', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower/place_overlap_and_waves', 0),
    ('stage05_publication', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/publication', 0),
    ('stage05_qualifications', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/publication/qualifications', 0),
    ('stage05_rankings_and_theorems', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/proofs/rankings_and_theorems', 0),
    ('stage05_requirement_applications_and_policy', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/declare/requirement_applications_and_policy', 0),
    ('stage05_selection_questions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/publication/selection_questions', 0),
    ('stage05_statements_and_transitions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/bodies/statements_and_transitions', 0),
    ('stage05_storage_shapes_and_witness_stubs', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/storage/shapes_and_witness_stubs', 0),
    ('stage05_typing_quotients', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/typing/quotients', 0),
    ('stage06_arrivals_and_captured_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/calls/arrivals_and_captured_contracts', 0),
    ('stage06_calls_and_storage_check', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/calls', 0),
    ('stage06_discharge_knowledge_index', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/discharge', 0),
    ('stage06_formation', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/obligations/formation', 0),
    ('stage06_obligation_checks', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/obligations/obligation_checks', 0),
    ('stage06_obligations', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/obligations', 0),
    ('stage06_proof_equality', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/equality', 0),
    ('stage06_proof_floats', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/floats', 0),
    ('stage06_proof_known', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/known', 0),
    ('stage06_proof_laws', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/laws', 0),
    ('stage06_proof_ordering', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/ordering', 0),
    ('stage06_proof_reuse_and_oracle', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/reuse_and_oracle', 0),
    ('stage06_proof_search', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/search', 0),
    ('stage06_publication', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/publication', 0),
    ('stage06_reports', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/reports', 0),
    ('stage06_storage', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage', 0),
    ('stage06_storage_backing', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/backing', 0),
    ('stage06_storage_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/bindings', 0),
    ('stage06_storage_establishment', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/establishment', 0),
    ('stage06_storage_lifecycle', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/lifecycle', 0),
    ('stage06_storage_log', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/log', 0),
    ('stage06_storage_omission', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/omission', 0),
    ('stage06_storage_places', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places', 0),
    ('stage06_storage_reads', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/reads', 0),
    ('stage06_storage_structure', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/structure', 0),
    ('stage06_storage_views', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/views', 0),
    ('stage06_verdict', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/verdict', 0),
    ('stage06_verdict_publication', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/publication/verdict_publication', 0),
    ('lowered_program_to_checked_program', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program', 0),
    ('stage06_joins_scope', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/control_flow/joins', 0),
    ('stage06_control_flow_check', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/control_flow', 0),
    ('stage06_effects', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/effects', 0),
    ('stage06_effects_check', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/effects/effects_check', 0),
    ('stage06_proof_counterexample', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/counterexample', 0),
    ('stage06_storage_loans', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/loans', 0),
    ('stage06_storage_reaching', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage/places/reaching', 0),
    ('stage06_verdict_checks', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/verdict/verdict_checks', 0),
    ('operation_operands', 'source/subsystems/compiler/psi-to-code/representations/operation-operands', 0),
    ('native_optimization_unit', 'source/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit', 0),
    ('backend_verified_optimization_input', 'source/subsystems/compiler/psi-to-code/representations/abstract-operations/verified-optimization-input', 0),
    ('native_optimization_unit_semantics', 'source/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit-semantics', 0),
    ('native_abstract_operations', 'source/subsystems/compiler/psi-to-code/representations/abstract-operations', 0),
    ('bound_framed_machine', 'source/subsystems/compiler/psi-to-code/representations/bound-framed-machine', 0),
    ('function_identity', 'source/subsystems/compiler/psi-to-code/representations/function-identity', 0),
    ('backend_body_facts', 'source/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts', 0),
    ('post_allocation_machine', 'source/subsystems/compiler/psi-to-code/representations/post-allocation-machine', 0),
    ('selected_analyses_admission', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/admission', 0),
    ('selected_analyses_live_ranges', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/live-ranges', 0),
    ('selected_liveness_flow', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/liveness-flow', 0),
    ('selected_analyses_precolored', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/precolored', 0),
    ('precolored_segment_placement', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/precolored/segment-placement', 0),
    ('precolored_split_requirements', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/precolored/split-requirements', 0),
    ('selected_analyses_recovery', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses/recovery', 0),
    ('selected_analyses_dataflow', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses', 0),
    ('normalized_foreign_call_plan', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/foreign-calls', 0),
    ('selected_instruction_compaction', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/compaction-analysis', 0),
    ('selected_instruction_effects', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/effects', 0),
    ('backend_selected_analysis_facts', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/published/facts', 0),
    ('backend_selected_body', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/published', 0),
    ('native_selected_instructions', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions', 0),
    ('physical_recipes', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/physical-recipes', 0),
    ('selected_instruction_program', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/program', 0),
    ('target_vocabulary', 'source/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary', 0),
    ('psi_program_identity', 'source/subsystems/compiler/psi/identities/program', 0),
    ('interpreter_activation_funding', 'source/subsystems/interpreter/instructions/execution/activation-funding', 0),
    ('interpreter_block_bindings', 'source/subsystems/interpreter/instructions/execution/block-bindings', 0),
    ('interpreter_call_frames', 'source/subsystems/interpreter/instructions/execution/call-frames', 0),
    ('interpreter_calls_and_components', 'source/subsystems/interpreter/instructions/execution/calls-and-components', 0),
    ('interpreter_element_views', 'source/subsystems/interpreter/instructions/structural/element-views', 0),
    ('interpreter_embedding_boundary_effects', 'source/subsystems/interpreter/embedding/boundary-effects', 0),
    ('interpreter_embedding_boundary_inputs', 'source/subsystems/interpreter/embedding/boundary-inputs', 0),
    ('interpreter_embedding_boundary_values', 'source/subsystems/interpreter/embedding/boundary-values', 0),
    ('interpreter_embedding_instance_and_program', 'source/subsystems/interpreter/embedding/instance-and-program', 0),
    ('interpreter_execution_capabilities', 'source/subsystems/interpreter/instructions/execution-capabilities', 0),
    ('interpreter_facade', 'source/subsystems/interpreter/facade', 0),
    ('interpreter_frame_and_cleanup', 'source/subsystems/interpreter/instructions/execution/frame-and-cleanup', 0),
    ('interpreter_host_imports_core', 'source/subsystems/interpreter/host/descriptor_grants', 0),
    ('interpreter_host_filesystem', 'source/subsystems/interpreter/host/filesystem', 0),
    ('linux_arguments', 'source/subsystems/interpreter/host/linux-arguments', 0),
    ('native_sponsor', 'source/subsystems/interpreter/host/native-sponsor', 0),
    ('native_worker', 'source/subsystems/interpreter/host/native-worker', 0),
    ('retained_image', 'source/subsystems/interpreter/host/retained-image', 0),
    ('storage_allocation', 'source/subsystems/interpreter/host/storage-allocation', 0),
    ('interpreter_memory_custody', 'source/subsystems/interpreter/memory/memory-custody', 0),
    ('interpreter_memory_materialization', 'source/subsystems/interpreter/memory/memory-materialization', 0),
    ('interpreter_memory_primitives', 'source/subsystems/interpreter/memory/memory-primitives', 0),
    ('interpreter_memory_providers', 'source/subsystems/interpreter/memory/memory-providers', 0),
    ('interpreter_memory_references', 'source/subsystems/interpreter/memory/memory-references', 0),
    ('interpreter_memory_storage', 'source/subsystems/interpreter/memory/memory-storage', 0),
    ('interpreter_native_worker_descriptors', 'source/subsystems/interpreter/host/guest_descriptors', 0),
    ('interpreter_original_homes', 'source/subsystems/interpreter/instructions/original-homes', 0),
    ('interpreter_record_constructors', 'source/subsystems/interpreter/instructions/structural/record-constructors', 0),
    ('interpreter_record_operands', 'source/subsystems/interpreter/instructions/structural/record-operands', 0),
    ('interpreter_record_storage_bytes', 'source/subsystems/interpreter/instructions/structural/record-storage-bytes', 0),
    ('interpreter_scalar_array_init_loans', 'source/subsystems/interpreter/instructions/structural/scalar-array-init-loans', 0),
    ('interpreter_structural_copy_observe', 'source/subsystems/interpreter/instructions/structural/structural-copy-observe', 0),
    ('interpreter_structural_establish_mutate', 'source/subsystems/interpreter/instructions/structural/structural-establish-mutate', 0),
    ('interpreter_structural_storage', 'source/subsystems/interpreter/instructions/structural/structural-storage', 0),
    ('interpreter_terminators', 'source/subsystems/interpreter/instructions/execution/terminators', 0),
    ('interpreter_vm_and_processor', 'source/subsystems/interpreter/instructions/execution/vm-and-processor', 0),
    ('pm_build_source_acquisition', 'source/subsystems/package-manager/dependencies/build-source-acquisition', 0),
    ('package_manager_bundled_artifact_store_and_storage', 'source/subsystems/package-manager/source-acquisition/storage/bundled-artifact-store-and-storage', 0),
    ('package_manager_cache_custody_and_snapshot_address', 'source/subsystems/package-manager/source-acquisition/storage/cache-custody-and-snapshot-address', 0),
    ('package_manager_cache_custody_locks_and_platform', 'source/subsystems/package-manager/source-acquisition/storage/cache-custody-locks-and-platform', 0),
    ('pm_candidate_errors_and_timings', 'source/subsystems/package-manager/review/candidate/candidate-errors-and-timings', 0),
    ('pm_candidate_review_and_roster', 'source/subsystems/package-manager/review/candidate/candidate-review-and-roster', 0),
    ('package_manager_captured_tree_and_snapshot', 'source/subsystems/package-manager/source-acquisition/captured-tree-and-snapshot', 0),
    ('pm_catalog_and_accepted', 'source/subsystems/package-manager/dependencies/catalog-and-accepted', 0),
    ('package_manager_compiler_input_and_build_resolution', 'source/subsystems/package-manager/dependencies/compiler-input-and-build-resolution', 0),
    ('pm_dependency_declarations_projection', 'source/subsystems/package-manager/dependencies/declarations-projection', 0),
    ('pm_dependency_graph_closure', 'source/subsystems/package-manager/dependencies/graph-closure', 0),
    ('package_manager_facade', 'source/subsystems/package-manager/facade', 0),
    ('package_manager_git_batch_protocol', 'source/subsystems/package-manager/source-acquisition/git/batch-protocol', 0),
    ('package_manager_git_cache_lifecycle_and_custody', 'source/subsystems/package-manager/source-acquisition/git/cache-lifecycle-and-custody', 0),
    ('package_manager_git_commit_and_tree_auth', 'source/subsystems/package-manager/source-acquisition/git/commit-and-tree-auth', 0),
    ('package_manager_git_executable_and_budget', 'source/subsystems/package-manager/source-acquisition/git/executable-and-budget', 0),
    ('package_manager_git_execution_and_exact_revision', 'source/subsystems/package-manager/source-acquisition/git/execution-and-exact-revision', 0),
    ('package_manager_git_object_and_cache_identity', 'source/subsystems/package-manager/source-acquisition/git/object-and-cache-identity', 0),
    ('package_manager_git_objects_auth_and_tree', 'source/subsystems/package-manager/source-acquisition/git/objects/objects-auth-and-tree', 0),
    ('package_manager_git_objects_projection_and_rows', 'source/subsystems/package-manager/source-acquisition/git/objects/objects-projection-and-rows', 0),
    ('package_manager_git_request_and_command_policy', 'source/subsystems/package-manager/source-acquisition/git/request-and-command-policy', 0),
    ('package_manager_git_resolution_acquisition', 'source/subsystems/package-manager/source-acquisition/git/resolution/acquisition', 0),
    ('package_manager_git_resolution_issuance_and_pins', 'source/subsystems/package-manager/source-acquisition/git/resolution/issuance-and-pins', 0),
    ('package_manager_git_resolution_selection_and_exact_objects', 'source/subsystems/package-manager/source-acquisition/git/resolution/selection-and-exact-objects', 0),
    ('package_manager_git_snapshot_and_member_materialization', 'source/subsystems/package-manager/source-acquisition/git/snapshot-and-member-materialization', 0),
    ('package_manager_git_tree_objects', 'source/subsystems/package-manager/source-acquisition/git/objects/tree-objects', 0),
    ('package_manager_git_workspace_session_and_declarations', 'source/subsystems/package-manager/source-acquisition/git/workspace-session-and-declarations', 0),
    ('package_manager_local_recovery_and_staging', 'source/subsystems/package-manager/source-acquisition/storage/recovery-and-staging', 0),
    ('package_manager_local_snapshot_publication', 'source/subsystems/package-manager/source-acquisition/storage/snapshot-publication', 0),
    ('package_manager_local_tree_capture_and_observation', 'source/subsystems/package-manager/source-acquisition/local/tree-capture-and-observation', 0),
    ('pm_lockfile_compilation_text', 'source/subsystems/package-manager/lockfile/compilation-text', 0),
    ('pm_lockfile_decisions', 'source/subsystems/package-manager/lockfile/decisions', 0),
    ('pm_lockfile_target_and_acceptance', 'source/subsystems/package-manager/lockfile/target-and-acceptance', 0),
    ('pm_lockfile_text_and_framing', 'source/subsystems/package-manager/lockfile/text-and-framing', 0),
    ('pm_policy_decisions_and_bindings', 'source/subsystems/package-manager/review/decision/policy-decisions-and-bindings', 0),
    ('pm_policy_report_summary', 'source/subsystems/package-manager/review/decision/policy-report-summary', 0),
    ('pm_project_orchestration_and_lock_target', 'source/subsystems/package-manager/project/orchestration-and-lock-target', 0),
    ('pm_restricted_build_grants', 'source/subsystems/package-manager/transaction/restricted-build-grants', 0),
    ('pm_review_compare_assembly', 'source/subsystems/package-manager/review/compare/assembly', 0),
    ('pm_review_compare_paths', 'source/subsystems/package-manager/review/compare/paths', 0),
    ('pm_review_document_and_report', 'source/subsystems/package-manager/review/inspect/review-document-and-report', 0),
    ('review_evidence_calling_and_signatures', 'source/subsystems/package-manager/review/evidence/calling-and-signatures', 0),
    ('pm_review_evidence_membership_and_acceptance', 'source/subsystems/package-manager/review/evidence/membership-and-acceptance', 0),
    ('pm_review_evidence_recovery_framing', 'source/subsystems/package-manager/review/evidence/recovery-framing', 0),
    ('pm_review_evidence_rows_and_text', 'source/subsystems/package-manager/review/evidence/rows-and-text', 0),
    ('package_manager_review_fingerprints_and_rendering', 'source/subsystems/package-manager/review/compare/review-fingerprints-and-rendering', 0),
    ('package_manager_review_audit', 'source/subsystems/package-manager/review/audit', 0),
    ('package_manager_review_candidate', 'source/subsystems/package-manager/review/candidate', 0),
    ('review_evidence_baseline_and_external_checks', 'source/subsystems/package-manager/review/evidence/validation/baseline-and-external-checks', 0),
    ('review_evidence_baseline_and_domain_encoding', 'source/subsystems/package-manager/review/evidence/encoding/baseline_and_domain_encoding', 0),
    ('baseline_inventory_and_data_validation', 'source/subsystems/package-manager/review/evidence/validation/baseline_inventory_and_data_validation', 0),
    ('review_evidence', 'source/subsystems/package-manager/review/evidence', 0),
    ('encoder_and_declarations', 'source/subsystems/package-manager/review/evidence/encoding/encoder_and_declarations', 0),
    ('framing_and_permission_acceptance', 'source/subsystems/package-manager/review/evidence/encoding/framing_and_permission_acceptance', 0),
    ('policy_rows_encoding', 'source/subsystems/package-manager/review/evidence/encoding/policy_rows_encoding', 0),
    ('review_evidence_provider_and_calling_checks', 'source/subsystems/package-manager/review/evidence/validation/provider-and-calling-checks', 0),
    ('review_evidence_public_and_signature_checks', 'source/subsystems/package-manager/review/evidence/validation/public-and-signature-checks', 0),
    ('recovery_clauses_and_external', 'source/subsystems/package-manager/review/evidence/recovery/clauses_and_external', 0),
    ('review_evidence_recovery_terminal_and_physical_calling', 'source/subsystems/package-manager/review/evidence/recovery/terminal_and_physical_calling', 0),
    ('review_evidence_representation_and_terminal_checks', 'source/subsystems/package-manager/review/evidence/validation/representation-and-terminal-checks', 0),
    ('shapes_and_policy_validation', 'source/subsystems/package-manager/review/evidence/validation/shapes_and_policy_validation', 0),
    ('signature_and_declaration_validation', 'source/subsystems/package-manager/review/evidence/validation/signature_and_declaration_validation', 0),
    ('text_recovery_and_external_validation', 'source/subsystems/package-manager/review/evidence/recovery/text_recovery_and_external_validation', 0),
    ('package_manager_snapshot_construction_and_modes', 'source/subsystems/package-manager/source-acquisition/snapshot-construction-and-modes', 0),
    ('package_manager_source_acquisition_identity', 'source/subsystems/package-manager/source-acquisition/identity', 0),
    ('package_manager_source_capture_filesystem_and_accounting', 'source/subsystems/package-manager/source-acquisition/local/source-capture-filesystem-and-accounting', 0),
    ('pm_source_patch_audit', 'source/subsystems/package-manager/review/source-patch-audit', 0),
    ('pm_staged_handoff_and_publication', 'source/subsystems/package-manager/project/staged-handoff-and-publication', 0),
    ('pm_subject_encoding', 'source/subsystems/package-manager/dependencies/subject-encoding', 0),
    ('pm_subject_requests_and_construction', 'source/subsystems/package-manager/dependencies/subject-requests-and-construction', 0),
    ('package_manager_subject_text_framing', 'source/subsystems/package-manager/dependencies/subject-text-framing', 0),
    ('pm_subject_validation_and_pins', 'source/subsystems/package-manager/dependencies/subject-validation-and-pins', 0),
    ('pm_transaction_planning_and_proposal', 'source/subsystems/package-manager/transaction/planning-and-proposal', 0),
    ('package_manager_transaction_primitives', 'source/subsystems/package-manager/transaction', 0),
    ('package_manager_tree_filesystem_and_capture_selection', 'source/subsystems/package-manager/source-acquisition/local/tree-filesystem-and-capture-selection', 0),
    ('package_manager_tree_traversal_and_batch_request', 'source/subsystems/package-manager/source-acquisition/local/tree-traversal-and-batch-request', 0),
    ('package_manager_workspace_acquisition_and_transaction', 'source/subsystems/package-manager/dependencies/workspace-acquisition-and-transaction', 0),
    ('package_manager_workspace_path_and_acceptance', 'source/subsystems/package-manager/dependencies/workspace-path-and-acceptance', 0),
    ('compiler_facade', 'source/subsystems/compiler/facade', 0),
    ('omega_arena', 'source/foundation/arena', 0),
    ('bounded_process', 'source/foundation/bounded-process', 0),
    ('bounded_process_capture_and_syscalls', 'source/foundation/bounded-process/capture_and_syscalls', 0),
    ('platform_custody', 'source/foundation/filesystem', 0),
    ('omega_worker_host', 'source/foundation/worker-host', 0),
    ('cli_command_policies', 'source/application/commands/policy', 0),
    ('cli_rewrite_analysis', 'source/application/commands/rewrite/analysis', 0),
    ('cli_inspection', 'source/application/inspection', 0),
    ('cli_options', 'source/application/arguments/options', 0),
    ('cli_execution', 'source/application/execution', 0),
    ('host_cpu', 'source/application/execution/host_cpu', 0),
    ('alpha_entry', 'source/application/execution/alpha_entry', 0),
    ('omega_interpreter', 'source/subsystems/interpreter', 0),
    ('omega_package_manager', 'source/subsystems/package-manager', 0),
    ('omega_bignum', 'source/foundation/bignum', 0),
    ('wire', 'source/foundation/wire', 0),
    ('backend_calling_conventions', 'source/subsystems/compiler/psi-to-code/targets/calling-conventions', 0),
    ('backend_isa_aarch64', 'source/subsystems/compiler/psi-to-code/targets/isa-aarch64', 0),
    ('backend_isa_x86_64', 'source/subsystems/compiler/psi-to-code/targets/isa-x86_64', 0),
    ('backend_register_model', 'source/subsystems/compiler/psi-to-code/targets/register-model', 0),
    ('backend_target', 'source/subsystems/compiler/psi-to-code/targets/target', 0),
    ('backend_target_aarch64', 'source/subsystems/compiler/psi-to-code/targets/target-aarch64', 0),
    ('backend_target_x86_64', 'source/subsystems/compiler/psi-to-code/targets/target-x86_64', 0),
    ('backend_wasm', 'source/subsystems/compiler/psi-to-code/targets/wasm', 0),
    ('backend_wasm_emit_and_component_wrap', 'source/subsystems/compiler/psi-to-code/targets/wasm/components/emit_and_component_wrap', 0),
    ('backend_wasm_id_table_and_imports_exports', 'source/subsystems/compiler/psi-to-code/targets/wasm/components/id_table_and_imports_exports', 0),
    ('backend_wasm_lower_function_and_coroutine', 'source/subsystems/compiler/psi-to-code/targets/wasm/lowering/function_and_coroutine', 0),
    ('backend_wasm_lower_ops', 'source/subsystems/compiler/psi-to-code/targets/wasm/lowering/ops', 0),
    ('build_input_trees', 'source/subsystems/compiler/build/inputs/trees', 0),
    ('build_inputs_declarations_and_library', 'source/subsystems/compiler/build/inputs/declarations/build-declarations-and-library', 0),
    ('build_planning', 'source/subsystems/compiler/build/planning', 0),
    ('compiler_build_inputs_anonymous_owner', 'source/subsystems/compiler/build/inputs/source/anonymous-owner', 0),
    ('control_graph', 'source/subsystems/compiler/psi/semantics/execution/control-graph', 0),
    ('encoding_and_layout_x86_peephole', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/post_alloc_opt/x86_peephole', 0),
    ('image_macho', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-macho', 0),
    ('image_pe', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-pe', 0),
    ('interpreter_atomics_and_call_args', 'source/subsystems/interpreter/instructions/execution/atomics-and-call-args', 0),
    ('interpreter_byte_sequences', 'source/subsystems/interpreter/instructions/structural/byte-sequences', 0),
    ('interpreter_host_imports', 'source/subsystems/interpreter/host/host-imports', 0),
    ('interpreter_host_numerics', 'source/subsystems/interpreter/host/numerics', 0),
    ('interpreter_memory_extents', 'source/subsystems/interpreter/memory/memory-extents', 0),
    ('interpreter_numeric_imports', 'source/subsystems/interpreter/numeric-imports', 0),
    ('interpreter_storage_access', 'source/subsystems/interpreter/memory/storage-access', 0),
    ('native_front_half_pipeline', 'source/subsystems/compiler/psi-to-code/driver/front_half_pipeline', 0),
    ('admit_native_pipeline', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/admit_pipeline', 0),
    ('backend_target_lowering_preparation', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/selection/preparation', 0),
    ('edge_transfer_construction', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/edge_transfers/construction', 0),
    ('select_native_pipeline', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/select_pipeline', 0),
    ('rewrite_selected_pipeline', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/rewrite_pipeline', 0),
    ('backend_isa_alpha', 'source/subsystems/compiler/psi-to-code/targets/isa-alpha', 0),
    ('canonical_native_pipeline', 'source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline', 0),
    ('allocate_native_pipeline', 'source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/allocate_pipeline', 0),
    ('emit_native_pipeline', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline', 0),
    ('native_image', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image', 0),
    ('native_image_elf', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-elf', 0),
    ('omega_record_storage', 'source/foundation/record-storage', 0),
    ('omega_source_text', 'source/foundation/source-text', 0),
    ('package_manager_local_capture_policy_and_identity', 'source/subsystems/package-manager/source-acquisition/local/capture-policy-and-identity', 0),
    ('package_manager_lockfile_primitives', 'source/subsystems/package-manager/lockfile', 0),
    ('package_manager_review_build_session', 'source/subsystems/package-manager/review/build_session', 0),
    ('package_manager_review_compare', 'source/subsystems/package-manager/review/compare', 0),
    ('package_manager_review_inspect', 'source/subsystems/package-manager/review/inspect', 0),
    ('package_manager_source_acquisition_local', 'source/subsystems/package-manager/source-acquisition/local', 0),
    ('package_manager_transaction_review_and_state', 'source/subsystems/package-manager/transaction/review-and-state', 0),
    ('package_review_decision', 'source/subsystems/package-manager/review/decision', 0),
    ('pm_bundled_build_store', 'source/subsystems/package-manager/project/bundled-build-store', 0),
    ('pm_dependency_declarations_edit', 'source/subsystems/package-manager/dependencies/declarations-edit', 0),
    ('pm_dependency_graph_reconcile', 'source/subsystems/package-manager/dependencies/graph-reconcile', 0),
    ('pm_project_services_and_command_state', 'source/subsystems/package-manager/project/services-and-command-state', 0),
    ('pm_publication_transaction', 'source/subsystems/package-manager/lockfile/publication-transaction', 0),
    ('pm_reviewed_host_packages', 'source/subsystems/package-manager/dependencies/reviewed-host-packages', 0),
    ('proof_admission_integer_bounds_and_open_terms', 'source/subsystems/compiler/psi/semantics/proofs/bounded/integer_rules/arithmetic/integer_bounds_and_open_terms', 0),
    ('psi_application_identity', 'source/subsystems/compiler/psi/identities/applications', 0),
    ('psi_artifact_codec', 'source/subsystems/compiler/psi/artifact/codec', 0),
    ('psi_artifact_wire', 'source/subsystems/compiler/psi/artifact/wire', 0),
    ('psi_callable_encoding', 'source/subsystems/compiler/psi/artifact/callable-encoding', 0),
    ('psi_declaration_encoding', 'source/subsystems/compiler/psi/artifact/declaration-encoding', 0),
    ('psi_default_integer_layouts', 'source/subsystems/compiler/psi/semantics/default-integer-layouts', 0),
    ('psi_effect_contracts', 'source/subsystems/compiler/psi/machines/effect-contracts', 0),
    ('psi_optimization_selections', 'source/subsystems/compiler/psi/artifact/optimization-selections', 0),
    ('psi_publication_records', 'source/subsystems/compiler/psi/artifact/publication', 0),
    ('psi_semantics_module_analyses', 'source/subsystems/compiler/psi/semantics/supply/module-analyses', 0),
    ('psi_verify', 'source/subsystems/compiler/psi/verify', 0),
    ('psi_tokens', 'source/subsystems/compiler/source-to-psi/representations/tokens', 0),
    ('admit_folded_entry_and_settlements', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/abstract_lowering/folded-entry-and-settlements', 0),
    ('admit_selected_input_and_loop_lengths', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/abstract_lowering/selected-input-and-loop-lengths', 0),
    ('backend_target_providers', 'source/subsystems/compiler/psi-to-code/verification/target-providers', 0),
    ('admit_abstract_lowering', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/abstract_lowering', 0),
    ('admit_callback_storage_and_signatures', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/calling_policy_plans/callback-storage-and-signatures', 0),
    ('admit_calling_policy_plans', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/calling_policy_plans', 0),
    ('admit_calling_policy_selection', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/calling_policy_plans/calling-policy-selection', 0),
    ('admit_machine_and_scalar_lowering', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/abstract_lowering/machine-and-scalar-lowering', 0),
    ('admit_program_entry', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/program_entry', 0),
    ('admit_storage_lowering', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/abstract_lowering/storage-lowering', 0),
    ('admit_target_supply', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/target_supply', 0),
    ('native_execution_reach', 'source/subsystems/compiler/psi-to-code/representations/target-bound-program/execution-reach', 0),
    ('native_execution_scope', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/execution-scope', 0),
    ('target_lowering_control_flow_and_calls', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/calls/control_flow_and_calls', 0),
    ('selected_slp_vectorize', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/slp_vectorize', 0),
    ('aggregate_array_and_zeroed_inputs', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/inputs/aggregate_array_and_zeroed', 0),
    ('arithmetic_policies_and_shifts', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/arithmetic_policies_and_shifts', 0),
    ('boolean_branch_fusion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/transport/boolean_branch_fusion', 0),
    ('boolean_value_and_conversion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/boolean_value_and_conversion', 0),
    ('control_flow_and_terminators', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_graph/control_flow_and_terminators', 0),
    ('local_slot_forwarding', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/transport/local_slot_forwarding', 0),
    ('shifted_alu_fusion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/transport/shifted_alu_fusion', 0),
    ('selected_instruction_operations', 'source/subsystems/compiler/psi-to-code/representations/selected-instructions/operations', 0),
    ('address_mode_fold', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/addressing/address-mode-fold', 0),
    ('cleanup_passes', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup/cleanup-passes', 0),
    ('scalar_immediates', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/scalar/scalar-immediates', 0),
    ('selected_address_fold_and_state', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/addressing/address-fold-and-state', 0),
    ('selected_ccmp', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/control_flow/ccmp', 0),
    ('strength_reduce_and_cleanup', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/scalar/strength-reduce-and-cleanup', 0),
    ('home_assignment', 'source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/allocation/home-assignment', 0),
    ('native_stage03_frame_layout', 'source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/frame_planning/frame-layout', 0),
    ('native_stage03_frame_protocol', 'source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/frame_planning/frame-protocol', 0),
    ('source_admission', 'source/subsystems/compiler/source-to-psi/representations/source-files/custody', 0),
    ('source_acquisition_selection', 'source/subsystems/package-manager/source-acquisition', 0),
    ('source_analysis', 'source/subsystems/source/analysis', 0),
    ('source_complexity', 'source/subsystems/source/complexity', 0),
    ('source_lexer_literals', 'source/subsystems/source/lexer-literals', 0),
    ('source_rewrite', 'source/subsystems/source/rewrite', 0),
    ('source_parser_expressions', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/expressions', 0),
    ('source_parser_token_input', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/token_input', 0),
    ('stage01_assembly_and_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/assembly', 0),
    ('stage01_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/contracts', 0),
    ('stage01_data_and_domain_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/data_and_domain_declarations', 0),
    ('stage01_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/dispatch', 0),
    ('stage01_domain_propositions_and_namespaces', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/domain_propositions_and_namespaces', 0),
    ('stage01_file_qualifiers', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/file_qualifiers', 0),
    ('stage01_machines_and_math_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations/machines_and_math_bindings', 0),
    ('stage01_operators_and_postfix', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/expressions/operators_and_postfix', 0),
    ('stage01_parameters_and_properties', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/parameters', 0),
    ('stage01_pattern_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/patterns/pattern_bindings', 0),
    ('stage01_pattern_rows', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/patterns/pattern_rows', 0),
    ('stage01_patterns_and_membership', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/patterns/patterns_and_membership', 0),
    ('stage01_statements_and_transitions', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/statements/statements_and_transitions', 0),
    ('stage01_types_and_cast_entries', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/types', 0),
    ('stage04_const_value_substitution', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes/specialization/const_value_substitution', 0),
    ('stage05_typing_types', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/read/typing/types', 0),
    ('stage06_proof_arithmetic', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/arithmetic', 0),
    ('syntax_trees_text', 'source/subsystems/compiler/source-to-psi/representations/syntax-trees', 0),
    ('sync_model', 'source/subsystems/compiler/psi/semantics/storage/synchronization/model', 0),
    ('admit_native_bindings', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/native_bindings', 0),
    ('admit_native_execution_and_exports', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/native_execution', 0),
    ('admit_provider_rows_and_review', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/providers', 0),
    ('admit_published_application', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/published_application', 0),
    ('admit_scalar_completion_and_custody', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/scalar-applications', 0),
    ('admitted_native_inputs_to_abstract_operations', 'source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations', 0),
    ('backend_image_emission', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission', 0),
    ('backend_native_artifact', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact', 0),
    ('backend_register_environment', 'source/subsystems/compiler/psi-to-code/targets/register-environment', 0),
    ('backend_runtime_abi', 'source/subsystems/compiler/psi-to-code/targets/runtime-abi', 0),
    ('backend_target_abi_driver', 'source/subsystems/compiler/psi-to-code/targets/target_abi_driver', 0),
    ('backend_target_layout', 'source/subsystems/compiler/psi-to-code/targets/layout', 0),
    ('backend_target_lowering', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering', 0),
    ('backend_target_lowering_function_signature_and_abi', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/calls/function_signature_and_abi', 0),
    ('backend_x86_64_encoding', 'source/subsystems/compiler/psi-to-code/targets/x86_64-encoding', 0),
    ('block_promotion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/block-promotion', 0),
    ('block_state', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/block-state', 0),
    ('body_encoding', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/encoding/body-encoding', 0),
    ('boundary_applications', 'source/subsystems/compiler/psi-to-code/representations/operation-evidence/boundary-applications', 0),
    ('call_inlining', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/call-inlining', 0),
    ('cleanup', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup', 0),
    ('compiler_psi_to_code', 'source/subsystems/compiler/psi-to-code', 0),
    ('dead_compare_admission', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/analysis/dead-compare-admission', 0),
    ('encoded_scalar_specialization', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/scalar/encoded-scalar-specialization', 0),
    ('encoding_admission_control_encoding', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/control_encoding', 0),
    ('encoding_admission_exit_requirements', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/exit_requirements', 0),
    ('encoding_admission_fragment_origins', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/fragment_origins', 0),
    ('encoding_admission_frame_protocol', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/frame_protocol', 0),
    ('encoding_admission_jump_threading', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/jump_threading', 0),
    ('encoding_admission_layout_relaxation', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/layout_relaxation', 0),
    ('encoding_admission_layout_validation', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/layout_validation', 0),
    ('encoding_admission_row_validation', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/row_validation', 0),
    ('encoding_and_layout', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout', 0),
    ('encoding_and_layout_body_object_pools', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/objects/body_object_pools', 0),
    ('encoding_and_layout_code_and_entry_layout', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/layout/code_and_entry_layout', 0),
    ('encoding_and_layout_entry_encoders', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/encoding/entry_encoders', 0),
    ('encoding_and_layout_fixed_activations', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/encoding/fixed_activations', 0),
    ('encoding_and_layout_import_and_internet_entries', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/encoding/import_and_internet_entries', 0),
    ('encoding_and_layout_text_section_and_imports', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/layout/text_section_and_imports', 0),
    ('exit_contract', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/functions/exit-contract', 0),
    ('external_coalescing', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup/external-coalescing', 0),
    ('fixed_activation_entries', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/encoding/fixed_activation_entries', 0),
    ('flag_ccmp_addr_cse', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/control_flow/flag-ccmp-addr-cse', 0),
    ('fragment_emission', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/objects/fragment-emission', 0),
    ('frame_application', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/functions/frame-application', 0),
    ('if_convert', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/control_flow/if-convert', 0),
    ('image_emission_body_footprint', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/body_footprint', 0),
    ('image_emission_boundary_result_and_bytes', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_artifact/boundary_result_and_bytes', 0),
    ('image_emission_completion_receipts', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_artifact/completion_receipts', 0),
    ('image_emission_component_object_and_shared', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object/component_object_and_shared', 0),
    ('image_emission_dynamic_elf', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/image/dynamic_elf', 0),
    ('image_emission_entry_effects', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/image/entry_effects', 0),
    ('image_emission_function_fragment_production', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/production', 0),
    ('image_emission_hosted_boundary_settlements', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/hosted_boundary_settlements', 0),
    ('image_emission_hosted_entry_storage', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/hosted_entry_storage', 0),
    ('image_emission_hosted_program', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/hosted_program', 0),
    ('image_emission_hosted_receiver_custody', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/hosted_receiver_custody', 0),
    ('image_emission_hosted_receiver_instructions', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/hosted_receiver_instructions', 0),
    ('image_emission_hosted_unit_entry', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/hosted_unit_entry', 0),
    ('image_emission_hosted_unit_stacks', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/hosted_unit_stacks', 0),
    ('image_emission_installed_stack', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_artifact/installed_stack', 0),
    ('image_emission_internal_calls', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/internal_calls', 0),
    ('image_emission_layout_selections', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/layout_selections', 0),
    ('image_emission_object_carriers_and_faults', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_artifact/carriers_and_faults', 0),
    ('image_emission_physical_entry', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/physical_entry', 0),
    ('image_emission_port_effects', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/port_effects', 0),
    ('image_emission_private_entry_origin', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entries/private_entry_origin', 0),
    ('image_emission_private_object_composition', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object/private_object_composition', 0),
    ('image_emission_published_entry_bytes', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/published_entry_bytes', 0),
    ('image_emission_runtime_scalar_custody', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_artifact/runtime_scalar_custody', 0),
    ('image_emission_stack_and_custody', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/stack_and_custody', 0),
    ('image_emission_stack_demand', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_artifact/stack_demand', 0),
    ('image_emission_structural_validation', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragments/structural_validation', 0),
    ('licm', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup/licm', 0),
    ('licm_and_slot_analysis', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/cleanup/licm-and-slot-analysis', 0),
    ('load_forwarding_and_dead_compare', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/analysis/load-forwarding-and-dead-compare', 0),
    ('native_artifact_abi_and_artifact_validation', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/abi_and_artifact_validation', 0),
    ('native_artifact_emission_and_identity', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/artifact_emission_and_identity', 0),
    ('native_artifact_foreign_calls', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/foreign_calls', 0),
    ('native_artifact_internal_and_fragment_custody', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/internal_and_fragment_custody', 0),
    ('native_artifact_operator_applications', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/operator_applications', 0),
    ('native_artifact_physical_hashing_and_projection', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/physical_hashing_and_projection', 0),
    ('native_artifact_provider_custody', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/provider_custody', 0),
    ('native_artifact_provider_replay_and_scope', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/provider_replay_and_scope', 0),
    ('native_artifact_provisions_and_fragments', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/provisions_and_fragments', 0),
    ('native_driver_saved_psi_to_native', 'source/subsystems/compiler/psi-to-code/driver/saved_psi_to_native', 0),
    ('native_encoding_admission', 'source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission', 0),
    ('native_intrinsics', 'source/subsystems/compiler/psi-to-code/targets/intrinsics', 0),
    ('native_stack_demand', 'source/subsystems/compiler/psi-to-code/representations/machine-code/stack-demand', 0),
    ('operation_evidence', 'source/subsystems/compiler/psi-to-code/representations/operation-evidence', 0),
    ('ordinary_layout_and_fallthrough', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/layout/ordinary-layout-and-fallthrough', 0),
    ('packed_inst_promotion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/vectors/packed-inst-promotion', 0),
    ('pair_memory_and_cleanup', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/addressing/pair-memory-and-cleanup', 0),
    ('pgo_layout', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/layout/pgo-layout', 0),
    ('preservation_compute', 'source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/allocation/preservation-compute', 0),
    ('pressure_order', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/pressure_order', 0),
    ('resolve_layout_and_views', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/resolve_layout_and_views', 0),
    ('scalar_float_promotion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/scalar/scalar-float-promotion', 0),
    ('selected_address_cse', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/addressing/address-cse', 0),
    ('selected_aegraph_bridge', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/bridge', 0),
    ('selected_aegraph_dp_extract', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/dp-extract', 0),
    ('selected_aegraph_egraph', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/egraph', 0),
    ('selected_aegraph_rewrites', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/rewrites', 0),
    ('selected_aegraph_trial', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/trial', 0),
    ('selected_constant_condition_rewrites', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/constant-condition-rewrites', 0),
    ('selected_copy_and_extension_rewrites', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/copy-and-extension-rewrites', 0),
    ('selected_flag_reuse', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/control_flow/flag-reuse', 0),
    ('selected_instructions_to_selected_instructions', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions', 0),
    ('selected_literal_fold_rewrites', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/literal-fold-rewrites', 0),
    ('selected_pair_memory', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/addressing/pair-memory', 0),
    ('selected_strength_reduce', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/scalar/strength-reduce', 0),
    ('selected_structural_and_progress', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/structural-and-progress', 0),
    ('slot_analysis', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/slot-analysis', 0),
    ('structural_records_arrays_and_runs', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural/records_arrays_and_runs', 0),
    ('text_placement_validation', 'source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/layout/text_placement_validation', 0),
    ('vec256_promotion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion/vectors/vec256-promotion', 0),
    ('vector_promotion', 'source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/selected_rewrites/vector_promotion', 0),
    ('psi_layouts_geometry', 'source/subsystems/compiler/psi/layouts/geometry', 0),
    ('standalone_request', 'source/subsystems/compiler/facade/standalone_request', 0),
    ('alpha_native_pipeline', 'source/subsystems/compiler/psi-to-code/driver/alpha_native_pipeline', 0),
    ('psiart_to_admitted_input', 'source/subsystems/compiler/psi-to-code/driver/psiart_to_admitted_input', 0),
    ('hardware', 'source/library/hardware', 3),
    ('system', 'source/library/system', 2),
    ('omega_language_core', 'source/library/core', 1),
)
# A plain requester names its Product registrations. Preparing stages
# bind suppliers separately, even when the Product uses the same alias.
CLI_DEPENDENCIES = {
    ('omega', 'build'): ('system',),
    'omega': (
        'backend_target',
        'build_input_trees',
        'build_inputs',
        'build_inputs_declarations_and_library',
        'compiler_build_inputs_build_observations',
        'build_inputs_source_snapshot',
        'build_filesystem_authority',
        'package_manager_source_acquisition_local',
        'application_source_to_native',
        'application_test_groups',
        'build_entry',
        'build_host_native_bindings',
        'build_host_requests',
        'compiler_build_manifest_planner',
        'product_publication',
        'build_evaluation_result',
        'build_evaluation_host_results',
        'psi_tokens',
        'syntax_trees_text',
        'stage01_data_and_domain_declarations',
        'psi_declaration_encoding',
        'psi_wire_structural_field_wire',
        'psi_wire_structural_type_wire',
        'psi_application_identity_display_and_package_apps',
        'build_planning',
        'compiler_build_inputs_anonymous_owner',
        'compiler_foundation',
        'compiler_build',
        'compiler_psi',
        'compiler_source_to_psi',
        'checked_program_to_psi',
        'omega_bignum',
        'omega_interpreter',
        'terminal_work',
        'omega_package_manager',
        'omega_source',
        'omega_source_text',
        'package_manager_local_capture_policy_and_identity',
        'pm_build_source_acquisition',
        'pm_bundled_build_store',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'psi_publication_records',
        'source_admission',
        'source_acquisition_selection',
        'source_analysis',
        'system',
        'wire',
        'compiler_facade',
        'omega_arena',
        'bounded_process',
        'bounded_process_capture_and_syscalls',
        'platform_custody',
        'omega_worker_host',
        'cli_command_policies',
        'cli_inspection',
        'cli_options',
        'cli_execution',
        'alpha_entry',
        'build_inputs_build_execution_inputs',
        'symbol_table',
        'typed_trees_type_system_indices',
        'prepared_source',
        'lowered_program_names',
        'checked_program',
        'pm_dependency_declarations_edit',
        'pm_dependency_declarations_projection',
        'compiler_driver_product_declarations',
        'build_registered_tests_observations',
        'source_complexity',
        'source_rewrite',
        'cli_rewrite_analysis',
    ),
    'compiler_hash_table': (
        'wire',
    ),
    'compiler_foundation': (
        'wire', 'compiler_hash_table', 'compiler_checked_output',
    ),
    'compiler_checked_output': (),
    'backend_isa_alpha': ('backend_target', 'bound_framed_machine', 'native_selected_instructions', 'target_vocabulary'),
    'application_source_to_native': (
        'omega_source',
        'native_abstract_operations',
        'syntax_trees_text',
        'build_inputs_build_execution_inputs',
        'build_inputs_import_resolution',
        'backend_target',
        'canonical_native_pipeline',
        'checked_program_to_psi',
        'compiler_source_to_psi',
        'compiler_foundation',
        'source_admission',
        'psi_application_identity',
        'syntax_trees_to_symbol_resolved_trees',
        'psi_service_surface',
        'symbol_table',
        'psi_wire_service_schema_wire',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'build_inputs_package_selection_and_generated',
        'compiler_driver_entry_targets_and_contracts',
        'psi_verify',
        'wire',
        'checked_program',
        'typed_trees_type_system_indices',
        'lowered_program_names',
        'prepared_source',
        'compiler_psi_to_code',
    ),
    'application_test_groups': (
        'build_evaluation_host_test_groups',
        'build_entry', 'compiler_source_to_psi', 'compiler_driver_product_declarations',
        'symbol_table', 'typed_trees_type_system_indices', 'syntax_trees_text',
        'source_admission', 'build_evaluation_host_results', 'build_evaluation_result',
        'compiler_foundation', 'checked_program_to_psi', 'omega_source_text',
        'build_host_requests', 'stage01_data_and_domain_declarations',
        'psi_artifact_codec', 'psi_declaration_encoding', 'omega_interpreter', 'psi_tokens',
        'build_host_native_bindings', 'prepared_source', 'lowered_program_names',
        'checked_program', 'psi_artifact_wire', 'backend_target', 'build_registered_tests_observations',
    ),
    'build_entry': (
        'psi_service_surface',
        'compiler_build_settings', 'build_package_entries_and_bindings', 'compiler_build_inputs_source_consumption',
        'wire', 'omega_interpreter', 'build_evaluation_activation', 'build_host_requests',
        'build_evaluation_host_product_queries', 'build_host_native_bindings',
        'psi_application_identity', 'psi_artifact_codec', 'psi_artifact_wire', 'psi_declaration_encoding',
        'psi_wire_structural_field_wire', 'psi_wire_structural_type_wire',
        'backend_target', 'build_inputs_declarations_and_library', 'compiler_build_manifest_planner',
        'compiler_build_inputs_anonymous_owner', 'build_planning_product', 'syntax_trees_text',
        'build_evaluation_host_results', 'build_evaluation_result', 'build_inputs',
        'build_inputs_build_execution_inputs', 'checked_program_to_psi',
        'compiler_driver_root_bindings_and_authored_defaults', 'compiler_foundation', 'omega_source_text',
        'pm_build_source_acquisition', 'pm_bundled_build_store', 'pm_staged_handoff_and_publication', 'pm_dependency_declarations_edit', 'psi_wire_block_wire',
        'source_acquisition_selection', 'source_admission', 'stage01_data_and_domain_declarations',
        'symbol_table', 'typed_trees_type_system_indices',
        'lowered_program_names', 'checked_program',
    ),
    'compiler_build_manifest_planner': (
        'backend_target', 'build_input_trees', 'build_inputs', 'build_inputs_declarations_and_library',
        'build_planning_product', 'build_time_evaluation', 'compiler_build_inputs_anonymous_owner',
        'compiler_build_inputs_build_value', 'compiler_build_model', 'compiler_build_settings',
        'compiler_foundation', 'product_publication', 'wire',
        'build_inputs_package_selection_and_generated',
    ),
    'compiler_build': ('compiler_build_manifest_planner', 'compiler_project_build_driver',
        'build_evaluation_activation', 'build_evaluation_admission', 'build_evaluation_host_product_queries', 'build_evaluation_host_results', 'build_evaluation_host_test_groups', 'build_evaluation_result', 'build_filesystem_authority', 'build_host_native_bindings', 'build_host_requests', 'build_input_trees', 'build_inputs', 'build_inputs_build_execution_inputs', 'build_inputs_completed_outputs', 'build_inputs_declarations_and_library', 'build_inputs_filesystem_runtime', 'build_inputs_filesystem_scope', 'build_inputs_import_resolution', 'build_inputs_logical_inventory_and_assembly', 'build_inputs_package_bundled_record', 'build_inputs_package_compilation_inputs', 'build_inputs_package_selection_and_generated', 'build_inputs_program_launch', 'build_inputs_source_entry_and_canonical_fs', 'build_inputs_source_frontier_and_file_read', 'build_inputs_source_imports', 'build_inputs_source_snapshot', 'build_package_entries_and_bindings', 'build_package_review', 'build_planning', 'build_planning_package_review_provider_review', 'build_planning_product', 'build_planning_source', 'build_program_launch', 'build_provider_closure_recovery', 'build_provider_identity_and_defaults', 'build_provider_schema_method_validation', 'build_providers_settled_roster', 'build_registered_tests_observations', 'build_time_evaluation', 'compiler_build_consent', 'compiler_build_inputs_anonymous_owner', 'compiler_build_inputs_build_observations', 'compiler_build_inputs_build_value', 'compiler_build_inputs_core_artifact_store', 'compiler_build_inputs_source_consumption', 'compiler_build_model', 'compiler_build_providers', 'compiler_build_settings', 'compiler_foundation', 'compiler_project_build', 'output_custody_and_obligations', 'product_publication', 'provider_and_native_bindings',
        'source_admission', 'symbol_table', 'typed_trees_type_system_indices',
    ),
    'psi_target_layouts': (),
    'build_time_evaluation': ('psi_target_layouts',),
    'build_evaluation_activation': (
        'compiler_build_settings', 'psi_artifact_wire', 'psi_declaration_encoding',
        'psi_wire_structural_field_wire', 'wire',
    ),
    'build_evaluation_admission': (),
    'compiler_build_consent': ('backend_target', 'compiler_build_model', 'omega_record_storage', 'wire',),
    'build_filesystem_authority': ('wire',),
    'build_program_launch': ('wire',),
    'build_host_native_bindings': ('omega_record_storage',),
    'build_evaluation_host_product_queries': ('compiler_foundation', 'wire',),
    'build_evaluation_host_test_groups': (),
    'build_host_requests': ('compiler_foundation', 'omega_source_text', 'source_admission',),
    'build_evaluation_host_results': ('build_evaluation_host_test_groups', 'build_host_requests', 'compiler_foundation', 'psi_artifact_wire', 'wire',),
    'build_evaluation_result': (
        'omega_record_storage', 'build_evaluation_host_results', 'symbol_table', 'psi_artifact_wire',
    ),
    'build_inputs_build_execution_inputs': (
        'wire', 'build_package_entries_and_bindings', 'compiler_build_inputs_source_consumption',
        'bundled_declarations',
        'build_inputs', 'build_inputs_declarations_and_library', 'build_inputs_import_resolution',
        'compiler_foundation', 'omega_source_text', 'source_admission', 'symbol_table', 'syntax_trees_text',
        'typed_trees_type_system_indices',
    ),
    'compiler_build_inputs_build_observations': ('backend_target', 'wire',),
    'compiler_build_inputs_build_value': ('backend_target', 'compiler_build_settings', 'compiler_foundation', 'wire',),
    'build_inputs': (
        'wire', 'build_input_trees', 'compiler_build_inputs_build_observations',
        'compiler_build_inputs_build_value', 'build_inputs_completed_outputs',
        'build_inputs_filesystem_runtime', 'build_inputs_filesystem_scope', 'output_custody_and_obligations',
        'build_inputs_product_queries', 'build_inputs_program_launch', 'build_inputs_declarations_and_library',
        'build_inputs_package_bundled_record', 'build_inputs_package_compilation_inputs',
        'build_package_entries_and_bindings', 'provider_and_native_bindings',
        'build_provider_identity_and_defaults', 'build_inputs_package_selection_and_generated',
        'compiler_build_inputs_anonymous_owner', 'compiler_build_inputs_core_artifact_store',
        'build_inputs_import_resolution', 'build_inputs_logical_inventory_and_assembly',
        'compiler_build_inputs_source_consumption', 'build_inputs_source_entry_and_canonical_fs',
        'build_inputs_source_frontier_and_file_read', 'build_inputs_source_imports',
        'build_inputs_source_snapshot',
    ),
    'build_inputs_completed_outputs': ('wire',),
    'build_inputs_filesystem_runtime': (),
    'build_inputs_filesystem_scope': (),
    'build_inputs_import_resolution': (),
    'build_inputs_logical_inventory_and_assembly': ('wire',),
    'output_custody_and_obligations': (),
    'build_inputs_package_bundled_record': ('wire',),
    'build_inputs_package_compilation_inputs': ('wire', 'build_package_entries_and_bindings'),
    'build_inputs_package_selection_and_generated': (
        'backend_target', 'compiler_driver_entry_targets_and_contracts', 'compiler_foundation',
        'source_admission', 'wire',
    ),
    'build_package_entries_and_bindings': ('wire',),
    'build_inputs_product_queries': (),
    'build_inputs_program_launch': (),
    'build_provider_identity_and_defaults': (),
    'provider_and_native_bindings': (),
    'compiler_build_inputs_source_consumption': ('wire', 'build_package_entries_and_bindings'),
    'build_inputs_source_entry_and_canonical_fs': (),
    'build_inputs_source_frontier_and_file_read': ('wire',),
    'build_inputs_source_imports': (),
    'build_inputs_source_snapshot': ('wire',),
    'build_package_review': (
        'compiler_build_providers', 'compiler_foundation', 'build_planning_package_review_provider_review',
        'compiler_build_inputs_source_consumption',
    ),
    'build_planning_package_review_provider_review': (),
    'build_planning_product': ('backend_target',),
    'build_registered_tests_observations': ('build_planning', 'backend_target', 'compiler_foundation'),
    'build_planning_source': ('build_evaluation_admission',),
    'compiler_project_build': (),
    'compiler_project_build_driver': (
        'backend_target', 'build_evaluation_activation', 'build_evaluation_admission',
        'build_evaluation_host_product_queries', 'build_evaluation_host_test_groups', 'build_evaluation_result',
        'build_filesystem_authority', 'build_planning_source', 'build_program_launch',
        'build_provider_schema_method_validation',
        'build_registered_tests_observations', 'build_time_evaluation', 'compiler_build_consent',
        'compiler_build_model', 'compiler_build_providers', 'compiler_build_settings', 'compiler_foundation',
        'compiler_project_build', 'product_publication', 'wire',
        'build_inputs_build_execution_inputs', 'compiler_build_inputs_anonymous_owner',
    ),
    'build_provider_schema_method_validation': (),
    'compiler_build_providers': (
        'backend_target', 'omega_source_text', 'wire', 'build_provider_schema_method_validation',
        'build_provider_closure_recovery', 'build_providers_settled_roster',
    ),
    'build_provider_closure_recovery': (),
    'build_providers_settled_roster': (),
    'product_publication': ('wire',),
    'compiler_build_settings': ('backend_target', 'compiler_foundation', 'wire',),
    'psi_access_capabilities': (),
    'psi_validated_placements': (),
    'psi_artifact_authorization': ('compiler_foundation', 'wire',),
    'psi_callable_encoding_catalogs': (),
    'psi_callable_encoding_evidence_signatures': (),
    'psi_callable_encoding_reach_and_proof_declarations': (),
    'psi_declaration_encoding_order_and_domains': (),
    'psi_declaration_encoding_term_tables_and_access': (),
    'psi_wire_assembly_exit': (),
    'psi_wire_atomic_operations': (),
    'psi_wire_block_wire': ('psi_declaration_encoding', 'wire',),
    'psi_wire_boundary_application_wire': (),
    'psi_wire_byte_sequences': (),
    'psi_wire_call_foundations': (),
    'psi_wire_call_operations': (),
    'psi_wire_callable_contracts': (),
    'psi_wire_calling_signatures': (),
    'psi_wire_canonical_order': (),
    'psi_wire_case_path_foundations': (),
    'psi_wire_contract_forms': (),
    'psi_wire_element_views': (),
    'psi_wire_external_provider_wire': (),
    'psi_wire_identity_formations': (),
    'psi_wire_machine_foundations': (),
    'psi_wire_machine_wire': ('psi_declaration_encoding',),
    'psi_wire_module_wire': (),
    'psi_wire_native_layouts': (),
    'psi_wire_obligation_evidence': (),
    'psi_wire_opaque_representations': (),
    'psi_wire_operation_validation': (),
    'psi_wire_proof_params_and_borrows': (),
    'psi_wire_proof_scope_wire': (),
    'psi_wire_provider_candidate_wire': (),
    'psi_wire_scalar_applications': (),
    'psi_wire_scalar_boundary_contracts': (),
    'psi_wire_scalar_condition_wire': (),
    'psi_wire_scalar_fields': (),
    'psi_wire_scalar_observations': (),
    'psi_wire_scalar_predicate_wire': (),
    'psi_wire_service_schema_wire': ('psi_declaration_encoding',),
    'psi_wire_storage_foundations': (),
    'psi_wire_storage_operations': ('psi_declaration_encoding',),
    'psi_wire_structural_field_wire': ('psi_declaration_encoding',),
    'psi_wire_structural_fields': (),
    'psi_wire_structural_place_wire': ('psi_declaration_encoding',),
    'psi_wire_structural_result_wire': ('psi_declaration_encoding',),
    'psi_wire_structural_signature_wire': (),
    'psi_wire_structural_transfers': (),
    'psi_wire_structural_type_foundations': (),
    'psi_wire_structural_type_wire': ('psi_declaration_encoding',),
    'psi_wire_suspension_wire': (),
    'psi_wire_terminator_wire': ('psi_declaration_encoding', 'wire',),
    'psi_wire_theorem_citations': (),
    'psi_wire_unoptimized_behavior': (),
    'psi_wire_value_foundations': (),
    'psi_execution': (),
    'psi_application_identity_const_and_framing': (),
    'psi_application_identity_display_and_package_apps': (),
    'psi_application_identity_type_identity_grammar': (),
    'psi_application_identity_type_identity_index': (),
    'psi_identities_table': (),
    'psi_interfaces_boundary_machines': (),
    'psi_interfaces_service_contracts': (),
    'psi_service_surface': ('wire',),
    'psi_layouts_native_layouts': (),
    'psi_layouts_overlays': (),
    'psi_machines_core': (),
    'psi_machine_operations': (),
    'psi_machine_primitives': (),
    'psi_proofs_evidence': (),
    'psi_proof_evidence': (),
    'psi_scalars': (),
    'psi_types_portable_propositions': ('wire',),
    'psi_types_qualifications': (),
    'psi_types_values': (),
    'psi_proof_admission': (),
    'psi_semantics_access_lifecycles': (),
    'access_referent': (),
    'psi_semantics_byte_operations': ('compiler_foundation',),
    'callable_reachable': (),
    'source_acquisition_selection': (
        'package_manager_captured_tree_and_snapshot', 'package_manager_source_acquisition_identity',
        'package_manager_source_acquisition_local', 'package_manager_snapshot_construction_and_modes',
        'package_manager_git_batch_protocol', 'package_manager_git_cache_lifecycle_and_custody',
        'package_manager_git_commit_and_tree_auth', 'package_manager_git_executable_and_budget',
        'package_manager_git_execution_and_exact_revision', 'package_manager_git_object_and_cache_identity',
        'package_manager_git_objects_auth_and_tree', 'package_manager_git_objects_projection_and_rows',
        'package_manager_git_tree_objects', 'package_manager_git_request_and_command_policy',
        'package_manager_git_resolution_acquisition', 'package_manager_git_resolution_issuance_and_pins',
        'package_manager_git_resolution_selection_and_exact_objects',
        'package_manager_git_snapshot_and_member_materialization',
        'package_manager_git_workspace_session_and_declarations',
        'package_manager_bundled_artifact_store_and_storage',
        'package_manager_cache_custody_and_snapshot_address',
        'package_manager_cache_custody_locks_and_platform', 'package_manager_local_recovery_and_staging',
        'package_manager_local_snapshot_publication',
    ),
    'stage01_contracts': (
        'stage01_signature_clauses_and_facts',
    ),
    'psi_semantics_logical_providers': (),
    'psi_semantics_membership_presentations': (),
    'psi_semantics_proof_bearing_scalar': ('compiler_foundation',),
    'psi_semantics_structural_projections': ('compiler_foundation', 'psi_access_capabilities',),
    'terminal_work': ('omega_record_storage',),
    'compiler_psi': ('access_referent', 'psi_semantics_membership_presentations', 'psi_semantics_byte_operations'),
    'compiler_compile_time_fixed_layouts_reflection': ('psi_layouts_geometry', 'psi_default_integer_layouts',),
    'compiler_compile_time_fixed_layouts_schema': (),
    'compiler_source_to_psi': (
        'source_files',
        'stage00_pull_stream',
        'compiler_compile_time_fixed_layouts_reflection',
        'compiler_compile_time_fixed_layouts_schema',
        'compiler_compile_time_fixed_layouts_tagged',
        'compiler_compile_time_fixed_layouts_validation',
        'checked_program',
        'lowered_program_names',
        'syntax_trees_display_and_root_bindings',
        'compiler_foundation',
        'compiler_driver_parsed_files',
        'omega_bignum',
        'prepared_source',
        'proof_admission_integer_bounds_and_open_terms',
        'psi_tokens',
        'source_lexer_literals',
        'source_parser_expressions',
        'source_parser_token_input',
        'stage01_assembly_and_signatures',
        'stage01_contracts',
        'stage01_data_and_domain_declarations',
        'stage01_declarations',
        'stage01_domain_propositions_and_namespaces',
        'stage01_file_qualifiers',
        'stage01_machines_and_math_bindings',
        'stage01_parameters_and_properties',
        'stage01_statements_and_transitions',
        'stage01_types_and_cast_entries',
        'stage04_const_value_substitution',
        'stage05_typing_types',
        'stage06_proof_arithmetic',
        'stage07_build_custody',
        'source_to_psi_compile_time_invocations',
        'stage00_bitmask_index',
        'source_lexer_simd_masks',
        'stage01_destructuring_and_local_data',
        'stage01_nested_data_and_bodies',
        'source_parser_patterns',
        'stage01_signature_clauses_and_facts',
        'stage01_unary_prefixes_and_constants',
        'syntax_trees_to_symbol_resolved_trees',
        'symbol_resolved_trees_to_typed_trees',
        'typed_trees_to_prepared_typed_trees',
        'prepared_typed_trees_to_lowered_program',
        'lowered_program_to_checked_program',
        'checked_program_to_psi',
        'sync_model',
        'syntax_trees_text',
        'hardware',
        'system',
        'symbol_resolved_trees_source_inputs',
        'symbol_table',
        'typed_trees_type_system_indices',
        'compiler_driver_entry_targets_and_contracts',
        'omega_source_text',
        'source_admission',
        'bundled_declarations',
        'wire',
        'typed_trees_boundary_and_numeric_declarations',
        'typed_trees_region_scopes_and_projection',
        'psi_artifact_wire',
        'psi_artifact_codec',
    ),
    'compiler_build_model': ('wire',),
    'source_to_psi_compile_time_invocations': (
        'compiler_compile_time_calls_arguments', 'compiler_compile_time_calls_execution',
        'compiler_compile_time_calls_program', 'compiler_compile_time_calls_round_callers',
        'compiler_compile_time_calls_schema_input', 'compiler_compile_time_calls_source_selection',
        'compiler_compile_time_calls_typed_call', 'compiler_compile_time_candidates_and_scopes',
        'compiler_compile_time_constants_arguments', 'compiler_compile_time_constants_initializers',
        'compiler_compile_time_constants_providers', 'compiler_compile_time_constants_validation',
        'compiler_compile_time_demand_order', 'compiler_compile_time_demanded_values',
        'source_to_psi_demands_and_frontier', 'source_to_psi_domain_access_plans',
        'compiler_compile_time_fixed_layouts_inventory', 'compiler_compile_time_fixed_layouts_placements',
        'compiler_compile_time_fixed_layouts_recasts', 'compiler_compile_time_fixed_layouts_schema',
        'psi_layouts_geometry', 'compiler_compile_time_fixed_layouts_reflection',
        'compiler_compile_time_fixed_layouts_tagged', 'compiler_compile_time_fixed_layouts_validation',
    ),
    'typed_trees_boundary_and_numeric_declarations': (),
    'typed_trees_native_locators_and_expression_spans': (),
    'typed_trees_primitive_operators_and_visibility': (),
    'typed_trees_region_scopes_and_projection': (),
    'typed_trees_selection_and_scoped_occurrences': (),
    'typed_trees_static_operand_binding': (),
    'typed_trees_type_system_indices': ('compiler_foundation', 'symbol_table', 'syntax_trees_text', 'psi_default_integer_layouts',),
    'compiler_compile_time_calls_arguments': (),
    'compiler_compile_time_calls_execution': (),
    'compiler_compile_time_calls_program': (),
    'compiler_compile_time_calls_round_callers': (),
    'compiler_compile_time_calls_schema_input': (),
    'compiler_compile_time_calls_source_selection': (),
    'compiler_compile_time_calls_typed_call': (),
    'compiler_compile_time_candidates_and_scopes': (),
    'compiler_compile_time_constants_arguments': (),
    'compiler_compile_time_constants_initializers': (),
    'compiler_compile_time_constants_providers': (),
    'compiler_compile_time_constants_validation': (),
    'compiler_compile_time_demand_order': (),
    'compiler_compile_time_demanded_values': ('compiler_compile_time_demand_order',),
    'source_to_psi_demands_and_frontier': (),
    'source_to_psi_domain_access_plans': (),
    'compiler_compile_time_fixed_layouts_inventory': (),
    'compiler_compile_time_fixed_layouts_placements': (),
    'compiler_compile_time_fixed_layouts_recasts': (),
    'compiler_compile_time_fixed_layouts_tagged': ('psi_layouts_geometry',),
    'compiler_compile_time_fixed_layouts_validation': ('psi_layouts_geometry',),
    'checked_program': (),
    'lowered_program_names': (
        'lowered_program_contracts_and_math', 'lowered_program_call_closure_and_providers',
        'lowered_program_width_inventory',
    ),
    'lowered_program_call_closure_and_providers': (),
    'lowered_program_contracts_and_math': (),
    'lowered_program_width_inventory': (),
    'prepared_source': ('symbol_table',),
    'bundled_declarations': ('compiler_foundation', 'wire',),
    'source_declarations': ('compiler_foundation', 'omega_source_text', 'source_admission',),
    'symbol_resolved_trees_lookup_and_source_queries': (),
    'symbol_resolved_trees_source_inputs': ('compiler_foundation', 'omega_source_text', 'source_admission',),
    'symbol_table': ('compiler_foundation', 'syntax_trees_text', 'source_declarations'),
    'syntax_trees_display_and_root_bindings': ('syntax_trees_text',),
    'source_files': (
        'compiler_foundation', 'bundled_declarations', 'source_admission',
    ),
    'compiler_build_inputs_core_artifact_store': ('wire',),
    'omega_diagnostics': ('omega_source_text', 'wire',),
    'compiler_driver_entry_targets_and_contracts': ('compiler_foundation', 'source_admission', 'wire',),
    'compiler_driver_parsed_files': ('syntax_trees_text', 'omega_diagnostics',),
    'compiler_driver_product_declarations': (),
    'compiler_driver_rewrite_analysis': (),
    'compiler_driver_root_bindings_and_authored_defaults': ('symbol_table', 'syntax_trees_text',),
    'stage00_pull_stream': ('psi_tokens', 'syntax_trees_text', 'source_lexer_literals',),
    'stage00_bitmask_index': (),
    'source_lexer_simd_masks': (),
    'stage01_destructuring_and_local_data': ('psi_tokens',),
    'stage01_nested_data_and_bodies': ('psi_tokens',),
    'source_parser_patterns': (
        'compiler_foundation', 'psi_tokens', 'syntax_trees_text', 'stage01_destructuring_and_local_data',
        'stage01_pattern_bindings', 'stage01_patterns_and_membership',
    ),
    'stage01_signature_clauses_and_facts': (),
    'stage01_unary_prefixes_and_constants': ('psi_tokens',),
    'syntax_trees_to_symbol_resolved_trees': ('compiler_foundation', 'psi_tokens', 'syntax_trees_text', 'symbol_table', 'symbol_resolved_trees_lookup_and_source_queries', 'stage02_assembly', 'stage02_authored_selection_ledger', 'stage02_blocks_and_spelled_integers', 'stage02_body_expression_symbols', 'stage02_body_lowering', 'stage02_call_selection_and_inference', 'stage02_clause_resolution', 'stage02_conformance_blocks', 'stage02_constants_classification', 'stage02_constants_normalization', 'stage02_constants_uses_and_selections', 'stage02_declaration_lowering', 'stage02_declaration_targets_and_domains', 'stage02_declared_types', 'stage02_deferred_bodies', 'stage02_domain_and_token_selections', 'stage02_generic_data_substitution', 'stage02_machine_equations', 'stage02_machine_lowering', 'stage02_names', 'stage02_namespace_resolution', 'stage02_namespace_validation', 'stage02_runtime_callables_and_predicates', 'stage02_selections', 'stage02_service_reaches_and_requirements', 'stage02_tables', 'stage02_top_level_declarations', 'stage02_trait_defaults', 'stage02_type_equations', 'stage02_type_reference_resolution',
        'syntax_trees_display_and_root_bindings',
    ),
    'stage02_assembly': (),
    'stage02_authored_selection_ledger': (),
    'stage02_blocks_and_spelled_integers': (),
    'stage02_body_expression_symbols': (),
    'stage02_body_lowering': (),
    'stage02_call_selection_and_inference': (),
    'stage02_clause_resolution': (),
    'stage02_conformance_blocks': (),
    'stage02_constants_classification': (),
    'stage02_constants_normalization': (),
    'stage02_constants_uses_and_selections': (),
    'stage02_declaration_lowering': (),
    'stage02_declaration_targets_and_domains': (),
    'stage02_declared_types': ('syntax_trees_text',),
    'stage02_deferred_bodies': (),
    'stage02_domain_and_token_selections': (),
    'stage02_generic_data_substitution': ('syntax_trees_text',),
    'stage02_machine_equations': (),
    'stage02_machine_lowering': (),
    'stage02_names': (
        'stage02_blocks_and_spelled_integers', 'stage02_body_expression_symbols', 'stage02_clause_resolution',
        'stage02_declaration_targets_and_domains', 'stage02_namespace_resolution',
        'stage02_namespace_validation', 'stage02_runtime_callables_and_predicates', 'stage02_tables',
        'stage02_top_level_declarations', 'stage02_type_reference_resolution',
    ),
    'stage02_namespace_resolution': (),
    'stage02_namespace_validation': (),
    'stage02_runtime_callables_and_predicates': (),
    'stage02_selections': (
        'stage02_authored_selection_ledger', 'stage02_call_selection_and_inference',
        'stage02_conformance_blocks', 'stage02_domain_and_token_selections',
        'stage02_service_reaches_and_requirements',
    ),
    'stage02_service_reaches_and_requirements': (),
    'stage02_tables': (),
    'stage02_top_level_declarations': (),
    'stage02_trait_defaults': (),
    'stage02_type_equations': (),
    'stage02_type_reference_resolution': ('symbol_table',),
    'symbol_resolved_trees_to_typed_trees': (
        'stage03_access_borrow_factory',
        'stage03_applied_callable_signatures',
        'stage03_constructor_applications',
        'stage03_contracts_and_signatures',
        'stage03_declarations_and_progress',
        'domain_casts_and_queries',
        'domain_constraints_and_aliases',
        'exhaustiveness',
        'stage03_items_and_atomics',
        'stage03_local_types',
        'stage03_package_escapes',
        'stage03_package_fields',
        'stage03_package_openings',
        'stage03_patterns',
        'stage03_selections',
        'stage03_type_reference_lowering',
        'stage03_typing_queries',
        'stage03_undeclared_type_names',
        'compiler_foundation',
        'source_declarations',
        'symbol_table',
        'syntax_trees_text',
        'typed_trees_primitive_operators_and_visibility',
        'typed_trees_static_operand_binding',
        'typed_trees_type_system_indices',
        'wire',
    ),
    'typed_trees_to_prepared_typed_trees': ('compiler_foundation', 'psi_layouts_geometry', 'omega_bignum', 'prepared_source', 'symbol_table', 'syntax_trees_text', 'typed_trees_type_system_indices',
        'stage04_applied_conformances', 'stage04_applied_implementation_args', 'stage04_call_sites', 'stage04_callable_binder', 'stage04_const_value_substitution', 'stage04_defaults_interrupts_and_math', 'stage04_domain_applications', 'stage04_finite_families_core', 'stage04_mathematical_definitions', 'stage04_preparation_passes', 'stage04_provider_methods', 'stage04_quotients_and_integer_families', 'stage04_reflection_targets', 'stage04_requirement_applications', 'stage04_specialization_applications', 'stage04_specialization_index', 'stage04_template_copy_validation', 'stage04_type_expression_sites',),
    'stage03_access_borrow_factory': (),
    'stage03_applied_callable_signatures': (),
    'stage03_constructor_applications': (),
    'stage03_contracts_and_signatures': (),
    'stage03_declarations_and_progress': ('compiler_foundation',),
    'domain_casts_and_queries': (),
    'domain_constraints_and_aliases': (),
    'exhaustiveness': (),
    'stage03_items_and_atomics': (),
    'stage03_local_types': ('wire',),
    'stage03_package_escapes': (),
    'stage03_package_fields': (),
    'stage03_package_openings': (),
    'stage03_patterns': (
        'exhaustiveness',
    ),
    'stage03_selections': ('compiler_foundation',),
    'stage03_type_reference_lowering': (),
    'stage03_typing_queries': (),
    'stage03_undeclared_type_names': (),
    'stage04_applied_conformances': ('compiler_checked_output',),
    'stage04_applied_implementation_args': ('compiler_checked_output',),
    'stage04_call_sites': ('compiler_checked_output',),
    'stage04_callable_binder': (),
    'stage04_defaults_interrupts_and_math': (),
    'stage04_domain_applications': ('compiler_checked_output',),
    'stage04_finite_families_core': (),
    'stage04_mathematical_definitions': (),
    'stage04_preparation_passes': (
        'compiler_checked_output', 'typed_trees_native_locators_and_expression_spans',
        'typed_trees_selection_and_scoped_occurrences', 'stage04_applied_conformances',
        'stage04_applied_implementation_args', 'stage04_call_sites', 'stage04_callable_binder',
        'stage04_domain_applications', 'stage04_provider_methods', 'stage04_requirement_applications',
        'stage04_specialization_applications', 'stage04_type_expression_sites',
        'stage04_const_value_substitution', 'stage04_defaults_interrupts_and_math',
        'stage04_finite_families_core', 'stage04_mathematical_definitions',
        'stage04_quotients_and_integer_families', 'stage04_reflection_targets', 'stage04_specialization_index',
        'stage04_template_copy_validation',
    ),
    'stage04_provider_methods': (),
    'stage04_quotients_and_integer_families': ('compiler_checked_output',),
    'stage04_reflection_targets': (),
    'stage04_requirement_applications': (),
    'stage04_specialization_applications': (),
    'stage04_specialization_index': ('compiler_checked_output',),
    'stage04_template_copy_validation': (),
    'stage04_type_expression_sites': ('compiler_checked_output',),
    'prepared_typed_trees_to_lowered_program': (
        'compiler_foundation', 'omega_source_text', 'syntax_trees_text', 'symbol_table',
        'typed_trees_type_system_indices', 'prepared_source', 'lowered_program_names',
        'stage05_array_storage', 'stage05_callables_and_abis', 'stage05_clauses_stratum_and_content',
        'stage05_lowering_core', 'stage05_lower_conditions_content_joins', 'stage05_machine_contracts',
        'stage05_machine_shape_and_components', 'stage05_place_overlap_and_waves', 'stage05_publication',
        'stage05_rankings_and_theorems', 'stage05_requirement_applications_and_policy',
        'stage05_statements_and_transitions', 'stage05_storage_shapes_and_witness_stubs',
        'stage05_lowering_components', 'stage05_typing_quotients', 'stage05_typing_types',
    ),
    'stage05_array_storage': (),
    'stage05_callables_and_abis': (),
    'stage05_clauses_stratum_and_content': (),
    'stage05_lowering_components': (
        'stage05_machine_conformers', 'stage05_machine_contracts',
        'stage05_machine_rows_and_witnesses', 'stage05_machine_shape_and_components',
    ),
    'stage05_lowering_core': (),
    'stage05_lower_conditions_content_joins': (),
    'stage05_machine_conformers': (),
    'stage05_machine_contracts': (),
    'stage05_machine_rows_and_witnesses': (),
    'stage05_machine_shape_and_components': (),
    'stage05_place_overlap_and_waves': (),
    'stage05_publication': (
        'stage05_qualifications', 'stage05_selection_questions',
    ),
    'stage05_qualifications': (),
    'stage05_rankings_and_theorems': (),
    'stage05_requirement_applications_and_policy': (),
    'stage05_selection_questions': (),
    'stage05_statements_and_transitions': (),
    'stage05_storage_shapes_and_witness_stubs': (),
    'stage05_typing_quotients': (),
    'stage06_calls_and_storage_check': (
        'stage06_arrivals_and_captured_contracts',
    ),
    'stage06_obligations': (
        'stage06_formation', 'stage06_obligation_checks',
    ),
    'stage06_publication': (
        'stage06_verdict_publication',
    ),
    'stage06_storage': (
        'stage06_storage_places',
    ),
    'stage06_storage_backing': (
        'compiler_foundation',
    ),
    'stage06_storage_places': (
        'stage06_storage_backing', 'stage06_storage_bindings', 'stage06_storage_establishment',
        'stage06_storage_lifecycle', 'stage06_storage_loans', 'stage06_storage_log', 'stage06_storage_omission',
        'stage06_storage_reaching', 'stage06_storage_reads', 'stage06_storage_structure',
        'stage06_storage_views',
    ),
    'stage06_storage_views': (
        'compiler_foundation',
    ),
    'stage06_verdict': (
        'stage06_verdict_checks',
    ),
    'lowered_program_to_checked_program': (
        'compiler_foundation', 'checked_program', 'lowered_program_names', 'typed_trees_type_system_indices',
        'stage06_control_flow_check', 'stage06_effects', 'stage06_effects_check', 'stage06_proof_arithmetic',
        'stage06_proof_counterexample', 'stage06_storage_loans', 'stage06_storage_reaching',
        'stage06_verdict_checks', 'stage06_calls_and_storage_check', 'stage06_discharge_knowledge_index',
        'stage06_obligations', 'stage06_proof_equality', 'stage06_proof_floats', 'stage06_proof_known',
        'stage06_proof_laws', 'stage06_proof_ordering', 'stage06_proof_reuse_and_oracle',
        'stage06_proof_search', 'stage06_publication', 'stage06_reports', 'stage06_storage', 'stage06_verdict',
    ),
    'stage06_control_flow_check': (
        'stage06_joins_scope',
    ),
    'stage06_effects': (),
    'stage06_effects_check': (),
    'stage06_proof_counterexample': (),
    'stage06_storage_loans': (),
    'stage06_storage_reaching': (),
    'stage06_verdict_checks': ('compiler_checked_output',),
    'checked_program_to_psi': (
        'checked_program', 'lowered_program_names', 'psi_application_identity', 'psi_artifact_codec', 'psi_artifact_wire', 'psi_wire_block_wire',
        'compiler_foundation', 'psi_wire_structural_type_wire', 'psi_wire_structural_field_wire',
        'psi_wire_storage_operations', 'syntax_trees_text',
        'symbol_table', 'typed_trees_type_system_indices',
        'stage07_accepted_production', 'stage07_build_bindings', 'stage07_build_companions',
        'stage07_build_custody', 'stage07_package_callables', 'stage07_package_review',
        'stage07_production_and_build', 'stage07_provider_supply',
        'stage07_publication_build_companions', 'stage07_publication_package_review',
        'stage07_publication_provider_supply', 'stage07_publication_selection_questions',
        'stage07_selection_publication', 'stage07_selection_declarations',
        'stage07_selection_questions', 'stage07_source', 'stage07_source_selections',
        'wire',
    ),
    'stage07_accepted_production': (),
    'stage07_build_bindings': (),
    'stage07_build_companions': (),
    'stage07_build_custody': (),
    'stage07_package_callables': (),
    'stage07_package_review': (),
    'stage07_production_and_build': (),
    'stage07_provider_supply': ('compiler_checked_output',),
    'stage07_publication_build_companions': (),
    'stage07_publication_package_review': (),
    'stage07_publication_provider_supply': (),
    'stage07_publication_selection_questions': (),
    'stage07_selection_publication': (),
    'stage07_selection_declarations': (),
    'stage07_selection_questions': (),
    'stage07_source': (
        'compiler_foundation', 'omega_record_storage', 'psi_artifact_authorization', 'psi_publication_records',
    ),
    'stage07_source_selections': (),
    'operation_operands': ('compiler_foundation', 'wire',),
    'native_optimization_unit': ('wire', 'function_identity'),
    'backend_verified_optimization_input': (
        'wire', 'compiler_foundation',
    ),
    'native_abstract_operations': (
        'wire', 'function_identity',
        'native_optimization_unit', 'operation_operands', 'target_vocabulary',
        'native_optimization_unit_semantics', 'backend_verified_optimization_input',
    ),
    'bound_framed_machine': ('function_identity', 'physical_recipes', 'target_vocabulary',),
    'function_identity': (),
    'backend_body_facts': (
        'wire', 'compiler_foundation',
    ),
    'post_allocation_machine': (
        'backend_register_model', 'backend_target', 'wire', 'backend_body_facts',
    ),
    'selected_analyses_dataflow': (
        'compiler_foundation', 'wire', 'selected_analyses_admission', 'selected_analyses_live_ranges',
        'selected_liveness_flow', 'selected_analyses_precolored', 'selected_analyses_recovery',
    ),
    'selected_analyses_admission': (),
    'selected_analyses_live_ranges': (),
    'selected_liveness_flow': (),
    'selected_analyses_precolored': ('precolored_segment_placement', 'precolored_split_requirements'),
    'precolored_segment_placement': (),
    'precolored_split_requirements': (),
    'selected_analyses_recovery': (),
    'backend_selected_analysis_facts': (
        'wire', 'compiler_foundation',
    ),
    'backend_selected_body': (
        'wire', 'compiler_foundation', 'backend_selected_analysis_facts',
    ),
    'native_selected_instructions': (
        'target_vocabulary', 'selected_instruction_compaction', 'selected_instruction_effects',
        'normalized_foreign_call_plan', 'selected_instruction_operations', 'selected_instruction_program',
        'selected_analyses_dataflow', 'physical_recipes', 'backend_selected_body',
    ),
    'physical_recipes': ('backend_target', 'post_allocation_machine',),
    'selected_instruction_program': (),
    'target_vocabulary': ('backend_target', 'function_identity', 'wire',),
    'psi_program_identity': ('wire',),
    'interpreter_activation_funding': (),
    'interpreter_block_bindings': (),
    'interpreter_call_frames': (),
    'interpreter_calls_and_components': (),
    'interpreter_element_views': ('wire', 'compiler_psi'),
    'interpreter_embedding_boundary_effects': (),
    'interpreter_embedding_boundary_inputs': (),
    'interpreter_embedding_boundary_values': (),
    'interpreter_embedding_instance_and_program': (),
    'interpreter_execution_capabilities': (),
    'interpreter_facade': (
        'interpreter_memory_primitives', 'interpreter_memory_providers',
        'interpreter_host_filesystem', 'interpreter_host_numerics', 'storage_allocation', 'interpreter_host_imports',
        'interpreter_activation_funding', 'interpreter_block_bindings', 'interpreter_call_frames',
        'interpreter_calls_and_components', 'interpreter_embedding_boundary_effects', 'interpreter_embedding_boundary_inputs',
        'interpreter_embedding_boundary_values', 'interpreter_embedding_instance_and_program', 'interpreter_execution_capabilities',
        'interpreter_frame_and_cleanup', 'interpreter_memory_custody', 'interpreter_memory_extents',
        'interpreter_memory_references', 'interpreter_memory_storage', 'interpreter_original_homes',
        'interpreter_record_constructors', 'interpreter_record_operands', 'interpreter_record_storage_bytes',
        'interpreter_structural_copy_observe', 'interpreter_structural_establish_mutate', 'interpreter_structural_storage',
        'interpreter_terminators', 'interpreter_vm_and_processor',
    ),
    'interpreter_frame_and_cleanup': (),
    'interpreter_host_imports_core': (),
    'interpreter_host_filesystem': (),
    'linux_arguments': ('wire',),
    'native_sponsor': ('native_worker',),
    'native_worker': ('wire',),
    'retained_image': (),
    'storage_allocation': (),
    'interpreter_memory_custody': (),
    'interpreter_memory_materialization': (),
    'interpreter_memory_primitives': ('compiler_foundation',),
    'interpreter_memory_providers': (),
    'interpreter_memory_references': (),
    'interpreter_memory_storage': (),
    'interpreter_native_worker_descriptors': (),
    'interpreter_original_homes': (),
    'interpreter_record_constructors': (),
    'interpreter_record_operands': (),
    'interpreter_record_storage_bytes': ('compiler_psi',),
    'interpreter_scalar_array_init_loans': (),
    'interpreter_structural_copy_observe': (),
    'interpreter_structural_establish_mutate': (),
    'interpreter_structural_storage': (),
    'interpreter_terminators': (),
    'interpreter_vm_and_processor': (),
    'pm_build_source_acquisition': (),
    'package_manager_bundled_artifact_store_and_storage': (),
    'package_manager_cache_custody_and_snapshot_address': (),
    'package_manager_cache_custody_locks_and_platform': (),
    'pm_candidate_errors_and_timings': (),
    'pm_candidate_review_and_roster': (),
    'package_manager_captured_tree_and_snapshot': (),
    'pm_catalog_and_accepted': (),
    'package_manager_compiler_input_and_build_resolution': (),
    'pm_dependency_declarations_projection': (),
    'pm_dependency_graph_closure': (),
    'package_manager_facade': (),
    'package_manager_git_batch_protocol': (),
    'package_manager_git_cache_lifecycle_and_custody': (),
    'package_manager_git_commit_and_tree_auth': (),
    'package_manager_git_executable_and_budget': (),
    'package_manager_git_execution_and_exact_revision': (),
    'package_manager_git_object_and_cache_identity': (),
    'package_manager_git_objects_auth_and_tree': (),
    'package_manager_git_objects_projection_and_rows': (),
    'package_manager_git_request_and_command_policy': (),
    'package_manager_git_resolution_acquisition': (),
    'package_manager_git_resolution_issuance_and_pins': (),
    'package_manager_git_resolution_selection_and_exact_objects': (),
    'package_manager_git_snapshot_and_member_materialization': (),
    'package_manager_git_tree_objects': (),
    'package_manager_git_workspace_session_and_declarations': (),
    'package_manager_local_capture_policy_and_identity': ('wire',),
    'package_manager_local_recovery_and_staging': (),
    'package_manager_local_snapshot_publication': (),
    'package_manager_local_tree_capture_and_observation': (),
    'pm_lockfile_compilation_text': (),
    'pm_lockfile_decisions': (),
    'pm_lockfile_target_and_acceptance': (),
    'pm_lockfile_text_and_framing': (),
    'pm_policy_decisions_and_bindings': (),
    'pm_policy_report_summary': (),
    'pm_project_orchestration_and_lock_target': (),
    'pm_restricted_build_grants': ('wire',),
    'pm_review_compare_assembly': (),
    'pm_review_compare_paths': (),
    'pm_review_document_and_report': (),
    'review_evidence_calling_and_signatures': (),
    'pm_review_evidence_membership_and_acceptance': (),
    'pm_review_evidence_recovery_framing': (),
    'pm_review_evidence_rows_and_text': (),
    'package_manager_review_fingerprints_and_rendering': (),
    'package_manager_review_audit': (),
    'package_manager_review_candidate': (
        'wire', 'pm_candidate_errors_and_timings', 'pm_candidate_review_and_roster',
    ),
    'review_evidence_baseline_and_external_checks': (),
    'review_evidence_baseline_and_domain_encoding': (),
    'baseline_inventory_and_data_validation': (),
    'review_evidence': (
        'compiler_foundation', 'wire', 'review_evidence_calling_and_signatures',
        'pm_review_evidence_membership_and_acceptance', 'pm_review_evidence_recovery_framing',
        'pm_review_evidence_rows_and_text', 'review_evidence_baseline_and_domain_encoding',
        'encoder_and_declarations', 'framing_and_permission_acceptance', 'policy_rows_encoding',
        'recovery_clauses_and_external', 'review_evidence_recovery_terminal_and_physical_calling',
        'text_recovery_and_external_validation', 'review_evidence_baseline_and_external_checks',
        'baseline_inventory_and_data_validation', 'review_evidence_provider_and_calling_checks',
        'review_evidence_public_and_signature_checks', 'review_evidence_representation_and_terminal_checks',
        'shapes_and_policy_validation', 'signature_and_declaration_validation',
    ),
    'encoder_and_declarations': (),
    'framing_and_permission_acceptance': (),
    'policy_rows_encoding': (),
    'review_evidence_provider_and_calling_checks': (),
    'review_evidence_public_and_signature_checks': (),
    'recovery_clauses_and_external': (),
    'review_evidence_recovery_terminal_and_physical_calling': (),
    'review_evidence_representation_and_terminal_checks': (),
    'shapes_and_policy_validation': (),
    'signature_and_declaration_validation': (),
    'text_recovery_and_external_validation': (),
    'package_manager_snapshot_construction_and_modes': (),
    'package_manager_source_acquisition_identity': (),
    'package_manager_source_capture_filesystem_and_accounting': (),
    'pm_source_patch_audit': ('wire',),
    'pm_staged_handoff_and_publication': ('pm_dependency_declarations_edit', 'wire',),
    'pm_subject_encoding': (),
    'pm_subject_requests_and_construction': (),
    'package_manager_subject_text_framing': (),
    'pm_subject_validation_and_pins': (),
    'pm_transaction_planning_and_proposal': (),
    'package_manager_transaction_primitives': (
        'pm_transaction_planning_and_proposal', 'pm_restricted_build_grants',
        'package_manager_transaction_review_and_state', 'wire', 'package_manager_review_inspect',
        'source_acquisition_selection',
    ),
    'package_manager_tree_filesystem_and_capture_selection': (),
    'package_manager_tree_traversal_and_batch_request': (),
    'package_manager_workspace_acquisition_and_transaction': (),
    'package_manager_workspace_path_and_acceptance': (),
    'compiler_facade': (
        'backend_target', 'build_inputs', 'compiler_build_manifest_planner', 'canonical_native_pipeline',
        'psi_artifact_codec', 'psi_artifact_wire', 'psi_publication_records', 'wire',
    ),
    'omega_arena': ('wire',),
    'bounded_process': (
        'system', 'bounded_process_capture_and_syscalls',
    ),
    'bounded_process_capture_and_syscalls': (),
    'platform_custody': ('omega_source_text', 'system',),
    'omega_worker_host': ('system',),
    'cli_command_policies': (),
    'cli_rewrite_analysis': (
        'compiler_foundation',
        'compiler_source_to_psi',
        'syntax_trees_text',
        'compiler_driver_rewrite_analysis',
        'lowered_program_names',
        'symbol_table',
        'omega_source',
        'source_rewrite',
        'omega_source_text',
    ),
    'cli_inspection': ('symbol_table', 'lowered_program_names'),
    'cli_options': ('backend_target', 'compiler_foundation', 'omega_diagnostics', 'omega_source_text', 'source_rewrite', 'wire',),
    'cli_execution': ('backend_target', 'compiler_foundation', 'host_cpu',),
    'host_cpu': ('compiler_foundation',),
    'alpha_entry': ('standalone_request', 'alpha_native_pipeline', 'compiler_source_to_psi', 'pm_bundled_build_store', 'system',),
    'omega_interpreter': ('compiler_foundation', 'terminal_work',
        'interpreter_atomics_and_call_args',
        'interpreter_byte_sequences', 'interpreter_host_imports', 'interpreter_host_numerics',
        'interpreter_memory_extents', 'interpreter_numeric_imports', 'interpreter_storage_access',
        'psi_artifact_codec', 'psi_artifact_wire', 'psi_declaration_encoding', 'psi_wire_structural_field_wire', 'psi_wire_structural_type_wire', 'wire', 'interpreter_activation_funding', 'interpreter_block_bindings', 'interpreter_call_frames', 'interpreter_calls_and_components', 'interpreter_element_views', 'interpreter_embedding_boundary_effects', 'interpreter_embedding_boundary_inputs', 'interpreter_embedding_boundary_values', 'interpreter_embedding_instance_and_program', 'interpreter_execution_capabilities', 'interpreter_facade', 'interpreter_frame_and_cleanup', 'interpreter_host_imports_core', 'interpreter_host_filesystem', 'linux_arguments', 'native_sponsor', 'native_worker', 'retained_image', 'storage_allocation', 'interpreter_memory_custody', 'interpreter_memory_materialization', 'interpreter_memory_primitives', 'interpreter_memory_providers', 'interpreter_memory_references', 'interpreter_memory_storage', 'interpreter_native_worker_descriptors', 'interpreter_original_homes', 'interpreter_record_constructors', 'interpreter_record_operands', 'interpreter_record_storage_bytes', 'interpreter_scalar_array_init_loans', 'interpreter_structural_copy_observe', 'interpreter_structural_establish_mutate', 'interpreter_structural_storage', 'interpreter_terminators', 'interpreter_vm_and_processor',),
    'omega_package_manager': (
        'pm_bundled_build_store',
        'package_manager_local_capture_policy_and_identity',
        'package_manager_lockfile_primitives',
        'package_manager_review_build_session',
        'package_manager_review_compare',
        'package_manager_review_inspect',
        'package_manager_transaction_review_and_state',
        'package_review_decision',
        'pm_dependency_declarations_edit',
        'pm_dependency_graph_reconcile',
        'pm_project_services_and_command_state',
        'pm_publication_transaction',
        'pm_reviewed_host_packages',
        'source_acquisition_selection',
        'wire',
        'pm_build_source_acquisition',
        'package_manager_bundled_artifact_store_and_storage',
        'package_manager_cache_custody_and_snapshot_address',
        'package_manager_cache_custody_locks_and_platform',
        'pm_candidate_errors_and_timings',
        'pm_candidate_review_and_roster',
        'package_manager_captured_tree_and_snapshot',
        'pm_catalog_and_accepted',
        'package_manager_compiler_input_and_build_resolution',
        'pm_dependency_declarations_projection',
        'pm_dependency_graph_closure',
        'package_manager_facade',
        'package_manager_git_batch_protocol',
        'package_manager_git_cache_lifecycle_and_custody',
        'package_manager_git_commit_and_tree_auth',
        'package_manager_git_executable_and_budget',
        'package_manager_git_execution_and_exact_revision',
        'package_manager_git_object_and_cache_identity',
        'package_manager_git_objects_auth_and_tree',
        'package_manager_git_objects_projection_and_rows',
        'package_manager_git_request_and_command_policy',
        'package_manager_git_resolution_acquisition',
        'package_manager_git_resolution_issuance_and_pins',
        'package_manager_git_resolution_selection_and_exact_objects',
        'package_manager_git_snapshot_and_member_materialization',
        'package_manager_git_tree_objects',
        'package_manager_git_workspace_session_and_declarations',
        'package_manager_local_recovery_and_staging',
        'package_manager_local_snapshot_publication',
        'package_manager_local_tree_capture_and_observation',
        'pm_lockfile_compilation_text',
        'pm_lockfile_decisions',
        'pm_lockfile_target_and_acceptance',
        'pm_lockfile_text_and_framing',
        'pm_policy_decisions_and_bindings',
        'pm_policy_report_summary',
        'pm_project_orchestration_and_lock_target',
        'pm_restricted_build_grants',
        'pm_review_compare_assembly',
        'pm_review_compare_paths',
        'pm_review_document_and_report',
        'review_evidence_calling_and_signatures',
        'pm_review_evidence_membership_and_acceptance',
        'pm_review_evidence_recovery_framing',
        'pm_review_evidence_rows_and_text',
        'package_manager_review_fingerprints_and_rendering',
        'package_manager_review_audit',
        'package_manager_review_candidate',
        'review_evidence_baseline_and_external_checks',
        'review_evidence_baseline_and_domain_encoding',
        'baseline_inventory_and_data_validation',
        'review_evidence',
        'encoder_and_declarations',
        'framing_and_permission_acceptance',
        'policy_rows_encoding',
        'review_evidence_provider_and_calling_checks',
        'review_evidence_public_and_signature_checks',
        'recovery_clauses_and_external',
        'review_evidence_recovery_terminal_and_physical_calling',
        'review_evidence_representation_and_terminal_checks',
        'shapes_and_policy_validation',
        'signature_and_declaration_validation',
        'text_recovery_and_external_validation',
        'package_manager_snapshot_construction_and_modes',
        'package_manager_source_acquisition_identity',
        'package_manager_source_capture_filesystem_and_accounting',
        'pm_source_patch_audit',
        'pm_staged_handoff_and_publication',
        'pm_subject_encoding',
        'pm_subject_requests_and_construction',
        'package_manager_subject_text_framing',
        'pm_subject_validation_and_pins',
        'pm_transaction_planning_and_proposal',
        'package_manager_transaction_primitives',
        'package_manager_tree_filesystem_and_capture_selection',
        'package_manager_tree_traversal_and_batch_request',
        'package_manager_workspace_acquisition_and_transaction',
        'package_manager_workspace_path_and_acceptance',
        'package_manager_source_acquisition_local',
    ),
    'omega_source': ('omega_source_text', 'source_analysis', 'source_complexity', 'source_lexer_literals', 'source_rewrite', 'wire',),
    'source_analysis': ('omega_source_text', 'wire',),
    'source_complexity': (),
    'source_rewrite': ('omega_source_text', 'wire',),
    'backend_calling_conventions': ('backend_target', 'compiler_foundation', 'psi_layouts_geometry', 'psi_default_integer_layouts', 'wire',),
    'backend_isa_aarch64': ('backend_calling_conventions', 'backend_target', 'backend_target_aarch64',
        'compiler_foundation', 'psi_layouts_geometry', 'selected_instruction_operations', 'wire',),
    'backend_isa_x86_64': ('backend_calling_conventions', 'backend_target', 'backend_target_x86_64',
        'compiler_foundation', 'psi_layouts_geometry', 'wire',),
    'backend_register_model': ('backend_target', 'wire',),
    'backend_target': ('compiler_foundation', 'wire',),
    'backend_target_aarch64': ('backend_calling_conventions', 'backend_register_model', 'backend_target',
        'compiler_foundation', 'psi_layouts_geometry', 'wire',),
    'backend_target_x86_64': ('backend_calling_conventions', 'backend_register_model', 'backend_target',
        'compiler_foundation', 'psi_layouts_geometry', 'wire',),
    'build_input_trees': ('wire',),
    'build_planning': ('backend_target', 'build_package_review', 'build_planning_product'),
    'compiler_build_inputs_anonymous_owner': ('build_input_trees', 'wire',),
    'encoding_and_layout_x86_peephole': (),
    'image_macho': ('backend_target', 'wire',),
    'image_pe': ('backend_target', 'wire', 'native_image'),
    'interpreter_atomics_and_call_args': (),
    'interpreter_byte_sequences': ('compiler_psi',),
    'interpreter_host_imports': (),
    'interpreter_host_numerics': (),
    'interpreter_memory_extents': (),
    'interpreter_numeric_imports': ('compiler_foundation',),
    'interpreter_storage_access': (),
    'backend_wasm': (
        'backend_wasm_emit_and_component_wrap', 'backend_wasm_lower_function_and_coroutine',
        'backend_wasm_id_table_and_imports_exports', 'backend_wasm_lower_ops',
        'native_abstract_operations', 'function_identity', 'operation_operands', 'target_vocabulary',
        'selected_analyses_dataflow',
    ),
    'canonical_native_pipeline': (
        'wire',
        'backend_wasm',
        'backend_calling_conventions',
        'function_identity',
        'native_optimization_unit',
        'operation_operands',
        'aggregate_array_and_zeroed_inputs',
        'local_slot_forwarding',
        'allocate_native_pipeline',
        'backend_target',
        'bound_framed_machine',
        'emit_native_pipeline',
        'native_abstract_operations',
        'native_front_half_pipeline',
        'native_selected_instructions',
        'native_stage03_frame_protocol',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'psi_wire_block_wire',
        'target_vocabulary',
        'compiler_foundation',
        'psiart_to_admitted_input',
    ),
    'allocate_native_pipeline': (
        'backend_target',
        'bound_framed_machine',
        'native_selected_instructions',
        'native_stage03_frame_layout',
        'native_stage03_frame_protocol',
        'home_assignment',
        'selected_analyses_dataflow',
        'target_vocabulary',
        'preservation_compute',
    ),
    'emit_native_pipeline': (
        'encoding_and_layout_entry_encoders',
        'native_stack_demand',
        'function_identity',
        'backend_isa_alpha',
        'backend_target_x86_64',
        'encoding_and_layout_x86_peephole',
        'backend_isa_aarch64',
        'backend_isa_x86_64',
        'backend_target',
        'bound_framed_machine',
        'image_macho',
        'image_pe',
        'native_image_elf',
        'native_selected_instructions',
        'selected_instruction_operations',
        'target_vocabulary',
        'backend_image_emission',
        'wire',
        'compiler_foundation',
    ),
    'native_image': ('backend_target', 'wire', 'text_placement_validation'),
    'native_image_elf': (
        'backend_target',
        'native_image',
        'wire',
        'native_stack_demand',
        'encoding_and_layout_entry_encoders',
    ),
    'omega_record_storage': ('omega_source_text', 'wire',),
    'package_manager_lockfile_primitives': (
        'package_manager_subject_text_framing',
        'pm_lockfile_compilation_text', 'pm_lockfile_decisions', 'pm_publication_transaction',
        'pm_lockfile_target_and_acceptance', 'pm_lockfile_text_and_framing',
    ),
    'package_manager_review_build_session': (),
    'package_manager_review_compare': (
        'wire', 'pm_review_compare_assembly', 'pm_review_compare_paths',
        'package_manager_review_fingerprints_and_rendering',
    ),
    'package_manager_review_inspect': (
        'pm_review_document_and_report',
    ),
    'package_manager_source_acquisition_local': (
        'package_manager_local_capture_policy_and_identity',
        'package_manager_source_capture_filesystem_and_accounting',
        'package_manager_local_tree_capture_and_observation',
        'package_manager_tree_filesystem_and_capture_selection',
        'package_manager_tree_traversal_and_batch_request',
    ),
    'package_manager_transaction_review_and_state': (),
    'package_review_decision': (
        'pm_policy_decisions_and_bindings', 'pm_policy_report_summary',
    ),
    'pm_bundled_build_store': ('build_inputs_declarations_and_library',
        'package_manager_local_capture_policy_and_identity', 'package_manager_source_acquisition_local', 'pm_dependency_declarations_edit', 'wire',),
    'pm_dependency_declarations_edit': ('wire',),
    'pm_dependency_graph_reconcile': (),
    'pm_project_services_and_command_state': (),
    'pm_publication_transaction': (),
    'pm_reviewed_host_packages': (),
    'psi_application_identity': (
        'wire', 'psi_application_identity_const_and_framing',
        'psi_application_identity_display_and_package_apps', 'psi_application_identity_type_identity_grammar',
        'psi_application_identity_type_identity_index',
    ),
    'psi_artifact_codec': (
        'psi_semantics_logical_providers',
        'psi_semantics_structural_projections',
        'psi_wire_block_wire',
        'psi_wire_machine_wire',
        'psi_wire_storage_operations',
        'psi_wire_structural_field_wire',
        'psi_wire_structural_place_wire',
        'psi_wire_structural_type_wire',
        'psi_wire_terminator_wire',
        'omega_record_storage',
        'omega_source_text',
        'psi_application_identity',
        'compiler_foundation',
        'psi_artifact_wire',
        'psi_callable_encoding',
        'psi_declaration_encoding',
        'psi_effect_contracts',
        'psi_publication_records',
        'psi_semantics_proof_bearing_scalar',
        'psi_types_portable_propositions',
        'wire',
        'psi_wire_service_schema_wire',
        'psi_wire_value_foundations',
        'psi_service_surface',
        'callable_reachable',
    ),
    'psi_artifact_wire': (
        'psi_wire_block_wire', 'psi_wire_call_operations', 'psi_wire_external_provider_wire',
        'psi_wire_machine_wire', 'psi_wire_service_schema_wire', 'psi_wire_storage_operations',
        'psi_wire_structural_field_wire', 'psi_wire_structural_place_wire', 'psi_wire_structural_result_wire',
        'psi_wire_structural_type_foundations', 'psi_wire_structural_type_wire', 'psi_wire_terminator_wire',
        'control_graph', 'psi_callable_encoding', 'psi_declaration_encoding', 'psi_optimization_selections',
        'psi_proof_admission', 'psi_semantics_proof_bearing_scalar', 'wire',
        'psi_wire_boundary_application_wire', 'psi_wire_assembly_exit', 'psi_wire_suspension_wire',
        'psi_wire_proof_params_and_borrows', 'psi_wire_proof_scope_wire', 'psi_wire_scalar_condition_wire',
        'psi_wire_scalar_predicate_wire', 'psi_wire_atomic_operations', 'psi_wire_structural_signature_wire',
        'psi_wire_module_wire', 'psi_wire_contract_forms', 'psi_wire_scalar_boundary_contracts',
        'psi_wire_call_foundations', 'psi_wire_callable_contracts', 'psi_wire_calling_signatures',
        'psi_wire_native_layouts', 'psi_wire_unoptimized_behavior', 'psi_wire_machine_foundations',
        'psi_wire_operation_validation', 'psi_wire_scalar_applications', 'psi_wire_scalar_fields',
        'psi_wire_scalar_observations', 'psi_wire_element_views', 'psi_wire_storage_foundations',
        'psi_wire_structural_fields', 'psi_wire_structural_transfers', 'psi_wire_byte_sequences',
        'psi_wire_case_path_foundations', 'psi_wire_opaque_representations', 'psi_wire_value_foundations',
        'psi_wire_canonical_order', 'psi_wire_provider_candidate_wire', 'psi_wire_obligation_evidence',
        'psi_wire_theorem_citations', 'psi_wire_identity_formations',
    ),
    'psi_callable_encoding': (
        'wire', 'psi_callable_encoding_catalogs', 'psi_callable_encoding_evidence_signatures',
        'psi_callable_encoding_reach_and_proof_declarations',
    ),
    'psi_declaration_encoding': (
        'wire', 'psi_declaration_encoding_order_and_domains', 'psi_declaration_encoding_term_tables_and_access',
    ),
    'psi_effect_contracts': ('wire',),
    'psi_optimization_selections': ('wire',),
    'psi_publication_records': ('omega_record_storage', 'omega_source_text', 'wire',),
    'psi_verify': (
        'access_referent',
        'control_graph',
        'psi_access_capabilities',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'psi_effect_contracts',
        'psi_execution',
        'psi_identities_table',
        'psi_interfaces_service_contracts',
        'psi_layouts_native_layouts',
        'psi_layouts_overlays',
        'psi_machine_primitives',
        'psi_machines_core',
        'psi_program_identity',
        'psi_proof_evidence',
        'psi_proofs_evidence',
        'psi_publication_records',
        'psi_scalars',
        'psi_semantics_access_lifecycles',
        'psi_types_qualifications',
        'psi_types_values',
        'psi_validated_placements',
        'wire',
        'psi_semantics_module_analyses',
    ),
    'admit_native_pipeline': ('function_identity', 'admit_abstract_lowering', 'admit_calling_policy_plans',
        'admit_calling_policy_selection', 'native_execution_scope',
        'admit_machine_and_scalar_lowering', 'admit_program_entry', 'admit_storage_lowering',
        'admit_target_supply', 'native_optimization_unit', 'native_abstract_operations', 'operation_operands', 'target_vocabulary'),
    'backend_target_lowering_preparation': ('native_optimization_unit', 'operation_operands'),
    'edge_transfer_construction': ('native_abstract_operations', 'native_selected_instructions'),
    'select_native_pipeline': (
        'backend_calling_conventions',
        'edge_transfer_construction',
        'backend_target_lowering_preparation',
        'native_optimization_unit',
        'arithmetic_policies_and_shifts',
        'boolean_branch_fusion',
        'boolean_value_and_conversion',
        'control_flow_and_terminators',
        'shifted_alu_fusion',
        'target_lowering_control_flow_and_calls',
        'selected_slp_vectorize',
        'native_abstract_operations',
        'native_selected_instructions',
        'selected_instruction_operations',
        'selected_instruction_program',
        'target_vocabulary',
        'operation_operands',
        'structural_records_arrays_and_runs',
        'backend_target_lowering',
        'wire',
        'compiler_foundation',
    ),
    'rewrite_selected_pipeline': (
        'selected_address_fold_and_state',
        'address_mode_fold',
        'selected_ccmp',
        'cleanup_passes',
        'scalar_immediates',
        'strength_reduce_and_cleanup',
        'native_selected_instructions',
        'selected_instruction_operations',
        'target_vocabulary',
        'selected_analyses_dataflow',
        'selected_constant_condition_rewrites',
        'wire',
        'compiler_foundation',
    ),
    'native_front_half_pipeline': (
        'function_identity',
        'native_optimization_unit',
        'target_vocabulary',
        'operation_operands',
        'admit_native_pipeline',
        'select_native_pipeline',
        'native_abstract_operations',
        'native_selected_instructions',
        'wire',
        'compiler_foundation',
        'selected_instructions_to_selected_instructions',
    ),
    'home_assignment': (),
    'native_stage03_frame_layout': (),
    'native_stage03_frame_protocol': ('backend_calling_conventions', 'bound_framed_machine', 'compiler_foundation'),
    'address_mode_fold': (),
    'cleanup_passes': (),
    'scalar_immediates': ('backend_target', 'wire',),
    'selected_address_fold_and_state': (),
    'selected_ccmp': (),
    'strength_reduce_and_cleanup': (),
    'admit_folded_entry_and_settlements': (
        'backend_target_providers',
    ),
    'backend_target_providers': (
        'wire', 'compiler_foundation',
    ),
    'admit_abstract_lowering': (
        'admit_folded_entry_and_settlements', 'admit_machine_and_scalar_lowering',
        'admit_selected_input_and_loop_lengths', 'admit_storage_lowering',
    ),
    'admit_calling_policy_plans': (
        'admit_callback_storage_and_signatures', 'admit_calling_policy_selection',
        'backend_calling_conventions',
    ),
    'admit_calling_policy_selection': (),
    'admit_machine_and_scalar_lowering': ('operation_operands',),
    'admit_program_entry': (),
    'admit_storage_lowering': (),
    'admit_target_supply': (),
    'native_execution_reach': (),
    'native_execution_scope': ('backend_target', 'native_execution_reach',),
    'target_lowering_control_flow_and_calls': (),
    'selected_slp_vectorize': (),
    'aggregate_array_and_zeroed_inputs': (),
    'arithmetic_policies_and_shifts': ('native_abstract_operations', 'native_selected_instructions'),
    'boolean_branch_fusion': (),
    'boolean_value_and_conversion': ('native_abstract_operations', 'native_selected_instructions', 'arithmetic_policies_and_shifts'),
    'control_flow_and_terminators': (),
    'local_slot_forwarding': (),
    'shifted_alu_fusion': (),
    'source_admission': ('compiler_foundation', 'omega_source_text', 'wire',),
    'source_parser_expressions': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input',
        'stage01_operators_and_postfix', 'stage01_pattern_bindings', 'stage01_patterns_and_membership',
        'stage01_unary_prefixes_and_constants', 'syntax_trees_text',
        'source_parser_patterns',
    ),
    'source_parser_token_input': ('compiler_foundation', 'psi_tokens', 'syntax_trees_text',),
    'stage01_data_and_domain_declarations': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'syntax_trees_text',),
    'syntax_trees_text': ('compiler_foundation',),
    'stage01_declarations': ('psi_tokens',),
    'stage01_domain_propositions_and_namespaces': ('psi_tokens', 'source_parser_token_input', 'syntax_trees_text',),
    'stage01_file_qualifiers': ('syntax_trees_text',),
    'stage01_machines_and_math_bindings': ('compiler_foundation', 'psi_tokens', 'source_parser_expressions',
        'source_parser_token_input', 'stage01_contracts', 'stage01_data_and_domain_declarations', 'stage01_declarations',
        'stage01_operators_and_postfix', 'stage01_parameters_and_properties', 'stage01_statements_and_transitions',
        'stage01_types_and_cast_entries', 'syntax_trees_text',),
    'stage01_operators_and_postfix': ('compiler_foundation', 'psi_tokens', 'syntax_trees_text',),
    'stage01_parameters_and_properties': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'stage01_types_and_cast_entries', 'syntax_trees_text',
        'omega_source_text',
    ),
    'stage01_pattern_bindings': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'syntax_trees_text',),
    'stage01_pattern_rows': ('psi_tokens', 'source_parser_token_input', 'stage01_pattern_bindings', 'stage01_patterns_and_membership', 'syntax_trees_text',),
    'stage01_patterns_and_membership': ('psi_tokens',),
    'stage01_statements_and_transitions': ('compiler_foundation', 'omega_source_text', 'psi_tokens',
        'source_parser_expressions', 'source_parser_patterns', 'source_parser_token_input', 'stage01_contracts',
        'stage01_destructuring_and_local_data', 'stage01_nested_data_and_bodies', 'stage01_parameters_and_properties',
        'stage01_pattern_bindings', 'stage01_pattern_rows', 'stage01_types_and_cast_entries', 'syntax_trees_text',
        'stage01_assembly_and_signatures',
    ),
    'stage01_types_and_cast_entries': ('compiler_foundation', 'psi_tokens', 'source_parser_expressions', 'source_parser_token_input', 'syntax_trees_text',),
    'stage04_const_value_substitution': (),
    'stage05_typing_types': (),
    'admitted_native_inputs_to_abstract_operations': (
        'native_abstract_operations',
        'admit_abstract_lowering',
        'admit_native_pipeline',
        'admit_callback_storage_and_signatures',
        'admit_calling_policy_plans',
        'admit_calling_policy_selection',
        'native_execution_scope',
        'admit_folded_entry_and_settlements',
        'admit_machine_and_scalar_lowering',
        'admit_native_bindings',
        'admit_native_execution_and_exports',
        'admit_program_entry',
        'admit_provider_rows_and_review',
        'admit_published_application',
        'admit_scalar_completion_and_custody',
        'admit_selected_input_and_loop_lengths',
        'admit_storage_lowering',
        'admit_target_supply',
    ),
    'backend_image_emission': (
        'encoding_and_layout',
        'native_image',
        'backend_native_artifact',
        'backend_target',
        'image_emission_body_footprint',
        'image_emission_boundary_result_and_bytes',
        'image_emission_completion_receipts',
        'image_emission_component_object_and_shared',
        'image_emission_dynamic_elf',
        'image_emission_entry_effects',
        'image_emission_function_fragment_production',
        'image_emission_hosted_boundary_settlements',
        'image_emission_hosted_entry_storage',
        'image_emission_hosted_program',
        'image_emission_hosted_receiver_custody',
        'image_emission_hosted_receiver_instructions',
        'image_emission_hosted_unit_entry',
        'image_emission_hosted_unit_stacks',
        'image_emission_installed_stack',
        'image_emission_internal_calls',
        'image_emission_layout_selections',
        'image_emission_object_carriers_and_faults',
        'image_emission_physical_entry',
        'image_emission_port_effects',
        'image_emission_private_entry_origin',
        'image_emission_private_object_composition',
        'image_emission_published_entry_bytes',
        'image_emission_runtime_scalar_custody',
        'image_emission_stack_and_custody',
        'image_emission_stack_demand',
        'image_emission_structural_validation',
    ),
    'backend_native_artifact': (
        'backend_target',
        'wire',
        'native_artifact_abi_and_artifact_validation',
        'native_artifact_emission_and_identity',
        'native_artifact_foreign_calls',
        'native_artifact_internal_and_fragment_custody',
        'native_artifact_operator_applications',
        'native_artifact_physical_hashing_and_projection',
        'native_artifact_provider_custody',
        'native_artifact_provider_replay_and_scope',
        'native_artifact_provisions_and_fragments',
    ),
    'backend_register_environment': ('wire', 'backend_target', 'backend_register_model'),
    'backend_runtime_abi': ('wire', 'compiler_foundation', 'backend_target'),
    'backend_target_abi_driver': (
        'wire',
        'compiler_foundation',
        'psi_layouts_geometry',
        'backend_target',
        'backend_target_layout',
        'backend_runtime_abi',
        'native_intrinsics',
        'backend_register_model',
        'backend_register_environment',
        'backend_calling_conventions',
        'backend_target_x86_64',
        'backend_target_aarch64',
        'backend_isa_x86_64',
        'backend_x86_64_encoding',
        'backend_isa_aarch64',
    ),
    'backend_target_layout': ('backend_target', 'backend_calling_conventions'),
    'backend_target_lowering': (
        'target_lowering_control_flow_and_calls',
        'backend_target_lowering_function_signature_and_abi',
    ),
    'backend_x86_64_encoding': ('wire', 'backend_target_x86_64'),
    'boundary_applications': ('wire',),
    'cleanup': ('cleanup_passes', 'external_coalescing', 'licm', 'licm_and_slot_analysis'),
    'compiler_psi_to_code': (
        'psi_artifact_codec',
        'psi_artifact_wire',
        'admitted_native_inputs_to_abstract_operations',
        'canonical_native_pipeline',
        'native_driver_saved_psi_to_native',
        'emit_native_pipeline',
        'native_image',
        'backend_wasm',
        'backend_target',
        'backend_target_abi_driver',
    ),
    'encoding_and_layout': (
        'wire',
        'backend_target',
        'native_encoding_admission',
        'body_encoding',
        'encoding_and_layout_body_object_pools',
        'encoding_and_layout_code_and_entry_layout',
        'encoding_and_layout_entry_encoders',
        'exit_contract',
        'fixed_activation_entries',
        'encoding_and_layout_fixed_activations',
        'fragment_emission',
        'frame_application',
        'encoding_and_layout_import_and_internet_entries',
        'ordinary_layout_and_fallthrough',
        'pgo_layout',
        'resolve_layout_and_views',
        'text_placement_validation',
        'encoding_and_layout_text_section_and_imports',
        'encoding_and_layout_x86_peephole',
    ),
    'load_forwarding_and_dead_compare': ('wire',),
    'native_driver_saved_psi_to_native': (
        'wire',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'backend_target',
        'canonical_native_pipeline',
        'emit_native_pipeline',
        'native_image_elf',
        'image_pe',
        'image_macho',
    ),
    'native_encoding_admission': (
        'wire',
        'backend_target',
        'encoding_admission_control_encoding',
        'encoding_admission_exit_requirements',
        'encoding_admission_fragment_origins',
        'encoding_admission_frame_protocol',
        'encoding_admission_jump_threading',
        'encoding_admission_layout_relaxation',
        'encoding_admission_layout_validation',
        'encoding_admission_row_validation',
    ),
    'native_intrinsics': ('wire', 'compiler_foundation'),
    'operation_evidence': ('wire', 'compiler_foundation', 'boundary_applications'),
    'pressure_order': ('wire', 'compiler_foundation'),
    'selected_aegraph_bridge': (
        'wire',
        'compiler_foundation',
        'psi_interfaces_boundary_machines',
        'psi_machine_operations',
        'psi_machines_core',
    ),
    'selected_aegraph_dp_extract': ('wire', 'compiler_foundation'),
    'selected_aegraph_egraph': ('compiler_checked_output',),
    'selected_instructions_to_selected_instructions': (
        'wire',
        'compiler_foundation',
        'selected_address_cse',
        'selected_address_fold_and_state',
        'address_mode_fold',
        'selected_aegraph_bridge',
        'selected_aegraph_dp_extract',
        'selected_aegraph_egraph',
        'selected_aegraph_rewrites',
        'selected_aegraph_trial',
        'block_promotion',
        'block_state',
        'call_inlining',
        'selected_ccmp',
        'cleanup',
        'cleanup_passes',
        'selected_constant_condition_rewrites',
        'selected_copy_and_extension_rewrites',
        'dead_compare_admission',
        'encoded_scalar_specialization',
        'external_coalescing',
        'flag_ccmp_addr_cse',
        'selected_flag_reuse',
        'if_convert',
        'licm',
        'licm_and_slot_analysis',
        'selected_literal_fold_rewrites',
        'load_forwarding_and_dead_compare',
        'packed_inst_promotion',
        'selected_pair_memory',
        'pair_memory_and_cleanup',
        'pressure_order',
        'rewrite_selected_pipeline',
        'scalar_float_promotion',
        'scalar_immediates',
        'slot_analysis',
        'selected_strength_reduce',
        'strength_reduce_and_cleanup',
        'selected_structural_and_progress',
        'vec256_promotion',
        'vector_promotion',
        'operation_evidence',
        'native_selected_instructions',
    ),
    'vector_promotion': (
        'selected_address_cse',
        'selected_address_fold_and_state',
        'address_mode_fold',
        'selected_pair_memory',
        'pair_memory_and_cleanup',
        'block_promotion',
        'block_state',
        'cleanup',
        'selected_ccmp',
        'flag_ccmp_addr_cse',
        'selected_flag_reuse',
        'if_convert',
        'encoded_scalar_specialization',
        'scalar_float_promotion',
        'scalar_immediates',
        'selected_strength_reduce',
        'strength_reduce_and_cleanup',
        'slot_analysis',
        'packed_inst_promotion',
        'vec256_promotion',
    ),
    'source_lexer_literals': ('omega_source_text',),
    'psi_layouts_geometry': ('omega_source_text', 'wire', 'compiler_foundation', 'psi_semantics_module_analyses',),
    'standalone_request': (),
    'alpha_native_pipeline': (
        'compiler_foundation',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'native_abstract_operations',
        'native_selected_instructions',
        'bound_framed_machine',
        'backend_target',
        'backend_isa_alpha',
        'psiart_to_admitted_input',
        'admit_native_pipeline',
        'select_native_pipeline',
        'native_stage03_frame_protocol',
        'allocate_native_pipeline',
    ),
    'psiart_to_admitted_input': (
        'wire',
        'compiler_foundation',
        'native_optimization_unit',
        'operation_operands',
        'function_identity',
        'target_vocabulary',
        'backend_calling_conventions',
        'psi_artifact_codec',
        'psi_artifact_wire',
        'native_abstract_operations',
        'backend_target',
        'aggregate_array_and_zeroed_inputs',
        'local_slot_forwarding',
    ),
}


def hosted_graph(snapshot, revision):
    if revision is None:
        return CLI_PACKAGES, CLI_DEPENDENCIES
    # Historical hosted deployments declared their explicit graph in this
    # adapter. Read only its two literals from the same Git revision as the
    # source blobs. Code from that revision never runs in the observer.
    path = 'tests/bootstrap/independent/construct.py'
    raw = deployment_origins.snapshot_file(snapshot, revision, path)
    if raw is None:
        raise ValueError('deployment revision has no explicit hosted graph')
    graph = {}
    for statement in ast.parse(raw, filename=path).body:
        if not isinstance(statement, ast.Assign) or len(statement.targets) != 1:
            continue
        target = statement.targets[0]
        if isinstance(target, ast.Name) and target.id in ('CLI_PACKAGES', 'CLI_DEPENDENCIES'):
            if target.id in graph:
                raise ValueError(f'duplicate historical graph input {target.id}')
            graph[target.id] = ast.literal_eval(statement.value)
    if set(graph) != {'CLI_PACKAGES', 'CLI_DEPENDENCIES'}:
        raise ValueError('deployment revision has no complete literal hosted graph')
    return graph['CLI_PACKAGES'], graph['CLI_DEPENDENCIES']


def scoped_graph(*, snapshot=ROOT, revision=None):
    packages, dependencies = hosted_graph(snapshot, revision)
    ordinals = {name: i for i, (name, _, _) in enumerate(packages)}
    product, build = [], []
    for key, aliases in dependencies.items():
        if isinstance(key, str):
            owner, edges = key, product
        elif isinstance(key, tuple) and len(key) == 2 and key[1] == 'build':
            owner, edges = key[0], build
        else:
            raise ValueError(f'unknown dependency scope {key!r}')
        edges.extend((ordinals[owner], ordinals[alias], alias) for alias in aliases)
    return packages, product, build


def package_graph(*, snapshot=ROOT, revision=None):
    """The closed-set wire and Product probes use only Product edges."""
    packages, product, _ = scoped_graph(snapshot=snapshot, revision=revision)
    return packages, product


ENTRY_NAME = b'entry_start'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate_build_sources(packages, sources, entries):
    if len(sources) > 2048 or len(entries) != len(packages):
        raise ValueError('expected one Build entry selection per package and at most 2048 Build units')
    keys = set()
    core = [i for i, (_, role) in enumerate(packages) if role == 1]
    for supplier, path, _ in sources:
        if not 0 <= supplier < len(packages):
            raise ValueError('Build source has no owning package')
        if any(part in ('', '.', '..') for part in path.split('/')) or '\\' in path or '\x00' in path:
            raise ValueError('invalid package-relative Build source path')
        if (supplier, path) in keys:
            raise ValueError('duplicate package-relative Build source')
        keys.add((supplier, path))
    for index, (requester, source) in enumerate(entries):
        if requester != index or not 0 <= source < len(sources):
            raise ValueError('missing, duplicate or invalid package Build entry selection')
        supplier, path, _ = sources[source]
        if (supplier, path) == (requester, 'build.omg'):
            continue
        if core != [supplier] or path != 'defaults/build.omg' or (requester, 'build.omg') in keys:
            raise ValueError('Build entry is neither its package root nor the selected core default')


def encode(packages, edges, units, entry_unit, entry_name, *, paths,
           build_sources=None, build_entries=None):
    """Return the wire and the three original Product metadata tables."""
    return _encode(packages, edges, units, entry_unit, entry_name, paths,
                   build_sources, build_entries)[:4]


def _encode(packages, edges, units, entry_unit, entry_name, paths, build_sources, build_entries):
    if (build_sources is None) != (build_entries is None):
        raise ValueError('Build files and entry selections must be supplied together')
    if build_sources is not None:
        validate_build_sources(packages, build_sources, build_entries)
    buffer = bytearray()

    def retain(data):
        start = len(buffer)
        buffer.extend(data)
        return start, len(buffer)

    package_rows = [(*retain(name.encode('ascii')), role) for name, role in packages]
    edge_rows = [(requester, target, *retain(alias.encode('ascii')))
                 for requester, target, alias in edges]
    entry_start, entry_end = retain(entry_name)
    unit_rows = [(package, *retain(data)) for package, data in units]
    # Keep source coordinates independent of the lengths of the filenames.
    unit_rows = [(*row, *retain(path.encode('utf-8')))
                 for row, path in zip(unit_rows, paths, strict=True)]
    build_rows = []
    if build_sources is not None:
        build_rows = [(supplier, *retain(data), *retain(path.encode('utf-8')))
                      for supplier, path, data in build_sources]
    # This adapter captures inputs for multiple routes. A constructor with a
    # smaller execution profile must receive and reject the actual packet.
    if len(package_rows) > 2048 or len(edge_rows) > 4096 or len(unit_rows) + len(build_rows) > 16384:
        raise ValueError('source inventory row capacity exceeded')
    if len(buffer) > 0xffffffff:
        raise ValueError('source arena length does not fit a wire word')
    version = 1 if build_sources is None else 2
    words = [0, version, len(package_rows), len(edge_rows), len(unit_rows), entry_unit,
             entry_start, entry_end, len(buffer)]
    if build_sources is not None:
        words.append(len(build_rows))
    for rows in (package_rows, edge_rows, unit_rows, build_entries or (), build_rows):
        for row in rows:
            words.extend(row)
    wire = struct.pack('<' + 'I' * len(words), *words) + buffer
    return wire, package_rows, edge_rows, unit_rows, build_rows


def working_sources(snapshot, package, imports=()):
    base = snapshot / package
    if not base.is_dir():
        raise FileNotFoundError(base)
    paths = []
    for directory, children, files in os.walk(base):
        parent = Path(directory)
        relative = PurePosixPath(parent.relative_to(base))
        children[:] = [name for name in children if owned_directory(
            package, relative / name, (parent / name / 'build.omg').is_file())]
        paths.extend(relative / name for name in files if name.endswith('.omg'))
    paths = set(paths) | {PurePosixPath(path.decode('ascii')) for path in imports}
    for path in sorted(paths):
        yield path, (base / path).read_bytes()


def committed_sources(snapshot, revision, package, imports=()):
    blobs = {PurePosixPath(path.decode('ascii')): oid for path, oid in
             deployment_origins.package_blobs(snapshot, revision, package.as_posix().encode('ascii'), imports).items()}
    with deployment_origins.blob_reader(snapshot) as read:
        for path, oid in sorted(blobs.items()):
            yield path, read(oid)


def product_role(role):
    # V1 has no Build registrations. An ordinary bundled dependency has
    # no compiler privileges beyond those of a local package.
    return 0 if role == 3 else role


def installed_library(snapshot, revision):
    """Capture every directory and regular file once, including the catalog."""
    rows = {}
    if revision is not None:
        listing = deployment_origins.git_object(snapshot, 'ls-tree', '-rtz', revision + ':source/library')
        with deployment_origins.blob_reader(snapshot) as read:
            for record in listing.rstrip(b'\0').split(b'\0'):
                metadata, path = record.split(b'\t', 1)
                mode, kind, oid = metadata.split()
                if (mode, kind) == (b'040000', b'tree'):
                    rows[path] = None
                elif mode in (b'100644', b'100755') and kind == b'blob':
                    rows[path] = (mode == b'100755', read(oid))
                else:
                    raise ValueError(f'unsupported installed library entry {path!r}')
    else:
        root = snapshot / 'source/library'
        pending = [root]
        while pending:
            directory = pending.pop()
            if not stat.S_ISDIR(directory.lstat().st_mode):
                raise ValueError(f'expected installed library directory {directory}')
            for entry in directory.iterdir():
                path = entry.relative_to(root).as_posix().encode()
                mode = entry.lstat().st_mode
                if stat.S_ISDIR(mode):
                    rows[path] = None
                    pending.append(entry)
                elif stat.S_ISREG(mode):
                    rows[path] = (bool(mode & 0o111), entry.read_bytes())
                else:
                    raise ValueError(f'unsupported installed library entry {path!r}')
    return rows


def installed_catalog(library):
    file = library.get(b'packages.tsv')
    if file is None:
        raise ValueError('missing installed package catalog')
    catalog = {}
    for line in file[1].splitlines():
        name, _, path = line.partition(b'\t')
        if (not re.fullmatch(rb'[a-z][a-z0-9]*(?:_[a-z0-9]+)*', name)
                or not deployment_origins.canonical_path(path)
                or name in catalog or path in catalog.values()):
            raise ValueError(f'invalid or duplicate installed package catalog row {line!r}')
        catalog[name] = path
    return catalog


def library_member(library, directory):
    if directory not in library or library[directory] is not None:
        raise ValueError(f'missing installed package directory {directory!r}')
    prefix = directory + b'/'
    rows = {path[len(prefix):]: file for path, file in library.items() if path.startswith(prefix)}
    for path in rows:
        if b'\\' in path or b'\0' in path or any(part in (b'', b'.', b'..') for part in path.split(b'/')):
            raise ValueError(f'invalid installed snapshot path {path!r}')
    return rows


def bundled_members(packages, library):
    """Bind each supplied name to its exact catalog directory before projection."""
    catalog = installed_catalog(library) if library is not None else {}
    for index, (name, root, role) in enumerate(packages):
        if role in (2, 3):
            directory = catalog.get(name.encode())
            if directory is None or root.encode() != b'source/library/' + directory:
                raise ValueError(f'installed package catalog does not supply {name} at {root}')
            yield index, directory, library_member(library, directory)


def tree_identity(rows, blake3_digest):
    """Match SourceIdentityHasher and toolchain_tree_identity on captured entries."""
    data = bytearray(b'omega-source-tree-v4\0' + struct.pack('<Q', len(rows)))
    for path, file in sorted(rows.items()):
        data.extend(b'entry' + struct.pack('<Q', len(path)) + path)
        if file is None:
            data.extend(b'directory' + struct.pack('<H', 0o555))
        else:
            executable, contents = file
            data.extend(b'file' + struct.pack('<BQ', executable, len(contents)))
            data.extend(contents)
    return blake3_digest(bytes(data))


def add_snapshot_file(rows, path, data):
    relative = PurePosixPath(path)
    if relative.is_absolute() or '..' in relative.parts or not relative.name:
        raise ValueError('invalid Alpha snapshot path')
    for parent in relative.parents:
        if parent != PurePosixPath('.'):
            key = parent.as_posix().encode()
            if rows.setdefault(key, None) is not None:
                raise ValueError('file used as snapshot directory')
    key = relative.as_posix().encode()
    if key in rows:
        raise ValueError('duplicate Alpha snapshot path')
    rows[key] = (False, data)


def snapshot_identity(rows):
    state = hashlib.sha256()
    for path, data in sorted(rows.items()):
        state.update(struct.pack('<I', len(path)) + path)
        state.update(b'D' if data is None else b'F' + hashlib.sha256(data[1]).digest())
    return state.digest()


def snapshot_entries(rows):
    return [(1 if file is None else 2, path, file) for path, file in sorted(rows.items())]


def installed_core(library, directory):
    """Select the same source files for request capture and compiler admission."""
    for path, file in library_member(library, directory).items():
        if file is not None and path.endswith(b'.omg'):
            yield PurePosixPath(path.decode()), file[1]


def bundled_package(name, directory, rows, library_id, core, default, blake3_digest):
    """Project a complete catalog member with no repository revision or navigation."""
    lineage = b'\x05' + library_id + struct.pack('<I', len(directory)) + directory
    tree = tree_identity(rows, blake3_digest)
    domain = b'omega-source-content-v1'
    content = blake3_digest(struct.pack('<Q', len(domain)) + domain
                            + struct.pack('<Q', 64) + tree.hex().encode())
    return dict(name=name, lineage_payload=lineage, member=b'', revision=b'', tree=tree,
                content=content, core=core, default=default, build=1 if b'build.omg' in rows else 2,
                role=1, snapshots=snapshot_entries(rows))


def alpha_request(packages, dependencies, sources, builds, *, build_dependencies=()):
    return alpha_capture(packages, dependencies, sources, builds, build_dependencies, None)[0]


def alpha_capture(packages, dependencies, sources, builds, build_dependencies, library):
    """Project the captured files into OCREQ, before closed-set arena encoding."""
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'conformance'))
    try:
        from vectors import (OCREQ_SUBJECT_LIMIT, blake3_digest, blake3_package_key, ocreq_multi_package_request)
    finally:
        sys.path.pop(0)

    if (len(packages) > 2048 or len(dependencies) + len(build_dependencies) > 8192
            or len(sources) + len(builds) > 8192):
        raise ValueError('Alpha request inventory exceeds capacity')
    snapshots = [{} for _ in packages]
    source_bytes = sum(len(data) for _, _, data in sources)
    source_count, build_count = len(sources), len(builds)
    total = source_bytes + sum(len(data) for _, _, data in builds)
    bundled = {}
    for index, directory, rows in bundled_members(packages, library):
        bundled[index] = directory
        snapshots[index] = rows
        for path, file in rows.items():
            if file is None:
                continue
            total += len(file[1])
            if path == b'build.omg':
                build_count += 1
            else:
                source_count += 1
                source_bytes += len(file[1])
    if source_count + build_count > 8192 or total > OCREQ_SUBJECT_LIMIT:
        raise ValueError('Alpha source content exceeds subject capacity')
    for owner, path, data in sources + builds:
        if owner in bundled:
            raise ValueError('bundled input supplied outside the installed library')
        add_snapshot_file(snapshots[owner], path, data)

    # Bind the workspace and core to the captured bytes, independently of
    # checkout location. Build selection stays with the receiving compiler.
    library_id = tree_identity(library, blake3_digest) if bundled else None
    identities = {i: snapshot_identity(rows) for i, rows in enumerate(snapshots) if i not in bundled}
    workspace = hashlib.sha256(b''.join(identities.values())).digest()
    core, = [index for index, (_, _, role) in enumerate(packages) if role == 1]
    default = hashlib.sha256(snapshots[core][b'defaults/build.omg'][1]).digest()
    # The closed set captures the implicit toolchain as a supplier. Its
    # snapshot still binds every owner above, but it is not a second root.
    # Preserve explicit edges and let the receiver check graph reachability.
    scopes = ((1, dependencies), (2, build_dependencies))
    implicit_core = core != 0 and not any(owner == core or target == core
                                          for _, rows in scopes for owner, target, _ in rows)
    ordered = []
    for index, (name, directory, _) in enumerate(packages):
        if index == core and implicit_core:
            continue
        rows = snapshots[index]
        if index in bundled:
            package = bundled_package(name.encode(), bundled[index], rows, library_id,
                                      identities[core], default, blake3_digest)
        else:
            member = directory.encode()
            lineage = b'\x03' + workspace + struct.pack('<I', len(member)) + member
            package = dict(name=name.encode(), lineage_payload=lineage, member=member,
                           revision=workspace, tree=identities[index], content=identities[index],
                           core=identities[core], default=default, build=1 if b'build.omg' in rows else 2,
                           role=1, snapshots=snapshot_entries(rows))
        if index == 0:
            package['role'] = 2
        ordered.append((blake3_package_key(package['name'], package['lineage_payload']), index, package))
    ordered.sort()
    indices = {original: index for index, (_, original, _) in enumerate(ordered)}
    # OCREQ orders by requester, alias, scope. The wire places scope
    # before alias, so native tuple order would split an alias's bindings.
    edges = [(indices[owner], scope, alias.encode(), indices[target])
             for scope, rows in scopes for owner, target, alias in rows]
    edges.sort(key=lambda row: (row[0], row[2], row[1]))
    wire, _ = ocreq_multi_package_request([package for _, _, package in ordered], edges, indices[0])
    return wire, {'contract': 'OCREQ V1 Alpha capture', 'input_sha256': digest(wire),
                  'input_bytes': len(wire), 'source_bytes': source_bytes,
                  'source_count': source_count, 'build_count': build_count}


def compiler_input(with_build_sources=False, *, revision=None, snapshot=ROOT, target='hosted', ocreq=False):
    if ocreq and (not with_build_sources or target != 'alpha_bootstrap'):
        raise ValueError('OCREQ requires the Alpha capture including Build sources')
    if revision is not None:
        deployment_origins.check_revision(snapshot, revision)
    package_specs, dependency_edges, build_edges = scoped_graph(snapshot=snapshot, revision=revision)
    if not with_build_sources:
        package_specs = [(name, root, product_role(role)) for name, root, role in package_specs]
    imports = deployment_origins.hosted_imports(snapshot, revision)
    if not imports.keys() <= {root.encode('ascii') for _, root, _ in package_specs}:
        raise ValueError('explicit hosted import belongs to an absent package')
    sources = []
    declarations = []
    build_sources = []
    library = None
    if ocreq and any(role in (2, 3) for _, _, role in package_specs):
        library = installed_library(snapshot, revision)
    for package, (_, directory, role) in enumerate(package_specs):
        if ocreq and role in (2, 3):
            continue
        root = PurePosixPath(directory)
        extra = imports.get(directory.encode('ascii'), ())
        if library is not None and role == 1:
            # Pin the implicit core from the same read as the installed packages.
            files = installed_core(library, root.relative_to('source/library').as_posix().encode())
        elif revision is None:
            files = working_sources(snapshot, root, extra)
        else:
            files = committed_sources(snapshot, revision, root, extra)
        build_inputs = {PurePosixPath('build.omg')}
        if package == 0:
            # The outer Build selects this authored interpreted Build entry.
            build_inputs.add(PurePosixPath('product.omg'))
        if role == 1:
            build_inputs.add(PurePosixPath('defaults/build.omg'))
        for relative, data in files:
            path = (root / relative).as_posix()
            if relative in build_inputs:
                build_sources.append((package, relative.as_posix(), data))
                declarations.append({'path': path, 'sha256': digest(data)})
            else:
                sources.append((package, path, data))
    # OCREQ identifies the application package. Only closed-set inputs
    # need an expected entry file and a preselected Build inventory.
    if ocreq:
        relative_sources = [(owner, PurePosixPath(path).relative_to(package_specs[owner][1]).as_posix(), data)
                            for owner, path, data in sources]
        return alpha_capture(package_specs, dependency_edges, relative_sources, build_sources,
                             build_edges, library)
    paths = [path for _, path, _ in sources]
    # The two entry_start machines belong to different files. Older snapshots
    # have only main.omg. The executed Build still has to confirm the binding.
    root = package_specs[0][1]
    alpha_entry = root + '/alpha_main.omg'
    entry = alpha_entry if target == 'alpha_bootstrap' and alpha_entry in paths else root + '/main.omg'
    entry_unit = paths.index(entry)
    build_entries = []
    if with_build_sources:
        roots = {(supplier, path): index for index, (supplier, path, _) in enumerate(build_sources)}
        default = next((roots.get((i, 'defaults/build.omg')) for i, (_, _, role) in enumerate(package_specs)
                        if role == 1), None)
        for requester in range(len(package_specs)):
            source = roots.get((requester, 'build.omg'), default)
            if source is None:
                raise ValueError('package has neither its own Build nor a captured core default')
            build_entries.append((requester, source))
    wire, packages, edges, units, build_rows = _encode(
        [(name, role) for name, _, role in package_specs], dependency_edges,
        [(package, data) for package, _, data in sources], entry_unit, ENTRY_NAME,
        [Path(path).relative_to(package_specs[package][1]).as_posix()
         for package, path, _ in sources],
        build_sources if with_build_sources else None, build_entries if with_build_sources else None)
    manifest = {
        'contract': 'closed-source-set construction; not OCREQ admission',
        'target': target, 'entry_unit': entry_unit, 'entry_name': ENTRY_NAME.decode(),
        'input_sha256': digest(wire), 'input_bytes': len(wire),
        'source_bytes': sum(len(data) for _, _, data in sources),
        'packages': [{'name': name, 'root': root, 'role': role, 'row': list(row)}
                     for (name, root, role), row in zip(package_specs, packages)],
        'edges': [list(row) for row in edges],
        'build_declarations_not_executed': declarations,
        'units': [{'id': index, 'package': package, 'path': path,
                   'start': row[1], 'end': row[2], 'path_start': row[3], 'path_end': row[4],
                   'sha256': digest(data)}
                  for index, ((package, path, data), row) in enumerate(zip(sources, units))],
    }
    if with_build_sources:
        manifest['closed_set_version'] = 2
        manifest['build_entries'] = build_entries
        manifest['build_units'] = [
            {'id': index, 'supplier': supplier, 'path': path, 'sha256': digest(data),
             'source_start': row[1], 'source_end': row[2], 'path_start': row[3], 'path_end': row[4]}
            for index, ((supplier, path, data), row) in enumerate(zip(build_sources, build_rows, strict=True))]
    if revision is not None:
        manifest['source_revision'] = revision
    return wire, manifest


def reported_source_locations(wire, manifest, offset):
    """Locate an arena byte in the verified packet, including either file at a boundary."""
    arena_start = len(wire) - struct.unpack_from('<I', wire, 32)[0]
    locations = []
    tables = [('Product', manifest['units'], 'start', 'end'),
              ('Build', manifest.get('build_units', []), 'source_start', 'source_end')]
    for kind, rows, start_key, end_key in tables:
        for row in rows:
            start, end = row[start_key], row[end_key]
            if not start <= offset <= end:
                continue
            path = row['path']
            if kind == 'Build':
                path = manifest['packages'][row['supplier']]['root'] + '/' + path
            prefix = wire[arena_start + start:arena_start + offset]
            locations.append({
                'kind': kind, 'ordinal': row['id'], 'path': path, 'sha256': row['sha256'],
                'byte': offset - start, 'line': prefix.count(b'\n') + 1,
                'byte_column': len(prefix) - prefix.rfind(b'\n'),
                'end_of_file': offset == end, 'wire_offset': arena_start + offset,
            })
    return locations


def epsilon_tape(observation):
    """Extract stdout only when the Epsilon construction entry exited zero."""
    if len(observation) < 5 or observation[0] != 0:
        return b'', {'epsilon_observation_prefix': observation[:40].hex()}
    code = int.from_bytes(observation[1:5], 'little', signed=True)
    outcome = {'epsilon_exit': code}
    if code == 0:
        return observation[5:], outcome
    if code in (1, 2, 3) and len(observation) == 9:
        outcome['source_offset'] = int.from_bytes(observation[5:], 'little')
    return b'', outcome


def construction_observation(observation, wire, manifest):
    tape, outcome = epsilon_tape(observation)
    if 'source_offset' in outcome:
        outcome['reported_source_locations'] = reported_source_locations(wire, manifest, outcome['source_offset'])
    return tape, outcome


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=ROOT / 'build/omega-construction/input.bin')
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--ocreq', action='store_true',
                        help='capture the Alpha OCREQ V1 request including authored Build sources')
    source.add_argument('--with-build-sources', action='store_true',
                        help='include package-owned Build sources and entry selections in a closed-set v2 input')
    source.add_argument('--prepared-revision', metavar='COMMIT',
                        help='verify an existing Alpha v2 packet and manifest against an exact Git commit')
    parser.add_argument('--epsilon-compiler', type=Path,
                        help='compiled Epsilon bootstrap compiler that writes a framed guest outcome')
    parser.add_argument('--output', type=Path, default=ROOT / 'build/omega-construction/omega.tape')
    args = parser.parse_args()
    producer = args.epsilon_compiler
    if args.ocreq and producer is not None:
        parser.error('--epsilon-compiler consumes closed-set packets, use the fixed-point gate for OCREQ')
    if producer is not None:
        paths = [args.input, args.input.with_suffix('.json'), args.input.with_suffix('.result.json'),
                 producer, args.output]
        if len({path.resolve() for path in paths}) != len(paths):
            parser.error('the constructor, input, manifests and output need distinct paths')
    manifest_path = args.input.with_suffix('.json')
    prepared = args.prepared_revision is not None
    try:
        wire, manifest = compiler_input(with_build_sources=prepared or args.with_build_sources or args.ocreq, ocreq=args.ocreq,
                                        revision=args.prepared_revision, target='alpha_bootstrap')
    except (ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))

    manifest_text = json.dumps(manifest, indent=2) + '\n'

    def matches_capture():
        try:
            return manifest_path.read_text() == manifest_text and args.input.read_bytes() == wire
        except (OSError, UnicodeError):
            return False

    if prepared:
        if not matches_capture():
            parser.error('prepared Alpha packet or manifest differs from the pinned deployment')
    else:
        args.input.parent.mkdir(parents=True, exist_ok=True)
        args.input.write_bytes(wire)
        manifest_path.write_text(manifest_text)
    if args.ocreq:
        print(f'Alpha OCREQ: {len(wire)} bytes sha256={manifest["input_sha256"]}')
        return 0
    print(f'compiler closure: {len(manifest["units"])} units, {manifest["source_bytes"]} source bytes; entry {manifest["units"][manifest["entry_unit"]]["path"]}::{ENTRY_NAME.decode()}')
    print(f'input: {args.input} sha256={manifest["input_sha256"]}')
    if producer is None:
        return 0
    compiler = producer.resolve(strict=True)
    compiler_sha = digest(compiler.read_bytes())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    result = subprocess.run([str(compiler)], input=wire, capture_output=True, check=False)
    tape, outcome = construction_observation(result.stdout, wire, manifest)
    if prepared:
        unchanged = matches_capture()
    else:
        current, _ = compiler_input(with_build_sources=args.with_build_sources, target='alpha_bootstrap')
        unchanged = current == wire
    unchanged = unchanged and digest(compiler.read_bytes()) == compiler_sha
    accepted = result.returncode == 0 and not result.stderr and bool(tape) and unchanged
    receipt = {'compiler': str(compiler), 'compiler_kind': 'epsilon-executable', 'compiler_sha256': compiler_sha,
               'input_sha256': manifest['input_sha256'], 'elapsed_seconds': time.monotonic() - started,
               'runner_sha256': compiler_sha, 'exit': result.returncode, 'stdout_bytes': len(result.stdout),
               'stdout_sha256': digest(result.stdout), 'stderr': result.stderr.decode(errors='replace'),
               'inputs_unchanged': unchanged, 'published': accepted, **outcome}
    if prepared:
        receipt['source_revision'] = args.prepared_revision
    if accepted:
        receipt.update(tape_bytes=len(tape), tape_sha256=digest(tape))
        with tempfile.NamedTemporaryFile(dir=args.output.parent, delete=False) as output:
            output.write(tape)
            temporary = Path(output.name)
        temporary.replace(args.output)
    args.input.with_suffix('.result.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
    return 0 if accepted else 1


if __name__ == '__main__':
    raise SystemExit(main())
