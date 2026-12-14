#!/usr/bin/env python3
"""Invoke the Omega compiler constructor on its actual closed source set.

This adapter orders exact files and explicit package edges. It performs no
Omega parsing, import rewriting, interpretation or code generation. Build
acquisition/provider admission is outside this separately supplied source set.
"""
import argparse
import ast
import hashlib
import json
import os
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
    ('omega_source', 'source/subsystems/source', 0),
    ('compiler_foundation', 'source/subsystems/compiler/foundation', 0),
    ('compiler_psi', 'source/subsystems/compiler/psi', 0),
    ('compiler_compile_time_fixed_layouts_reflection', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts_reflection', 0),
    ('compiler_compile_time_fixed_layouts_schema', 'source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts_schema', 0),
    ('compiler_source_to_psi', 'source/subsystems/compiler/source-to-psi', 0),
    ('checked_program_to_psi', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi', 0),
    ('stage07_accepted_production', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/accepted_production', 0),
    ('stage07_build_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build_bindings', 0),
    ('stage07_build_companions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build_companions', 0),
    ('stage07_build_custody', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build_custody', 0),
    ('stage07_package_callables', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/package_callables', 0),
    ('stage07_package_review', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/package_review', 0),
    ('stage07_production_and_build', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/production_and_build', 0),
    ('stage07_provider_supply', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/provider_supply', 0),
    ('stage07_publication_build_companions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/publication/build_companions', 0),
    ('stage07_publication_package_review', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/publication/package_review', 0),
    ('stage07_publication_provider_supply', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/publication/provider_supply', 0),
    ('stage07_publication_selection_questions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/publication/selection_questions', 0),
    ('stage07_selection_publication', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/selection-publication', 0),
    ('stage07_selection_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/selection_declarations', 0),
    ('stage07_selection_questions', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/selection_questions', 0),
    ('stage07_source', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source', 0),
    ('stage07_source_selections', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/source_selections', 0),
    ('source_to_psi_driver', 'source/subsystems/compiler/source-to-psi/driver', 0),
    ('source_files', 'source/subsystems/compiler/source-to-psi/representations/source-files', 0),
    ('compiler_build_inputs_core_artifact_store', 'source/subsystems/compiler/build/inputs/core-artifact-store', 0),
    ('omega_diagnostics', 'source/foundation/diagnostics', 0),
    ('compiler_driver_advisories', 'source/subsystems/compiler/source-to-psi/driver/advisories', 0),
    ('compiler_driver_authored_requests', 'source/subsystems/compiler/source-to-psi/driver/authored_requests', 0),
    ('compiler_driver_build_imports_and_source_activation', 'source/subsystems/compiler/source-to-psi/driver/build_imports_and_source_activation', 0),
    ('compiler_driver_compile_build', 'source/subsystems/compiler/source-to-psi/driver/compile_build', 0),
    ('compiler_driver_compile_product', 'source/subsystems/compiler/source-to-psi/driver/compile_product', 0),
    ('compiler_driver_core_store', 'source/subsystems/compiler/source-to-psi/driver/core_store', 0),
    ('compiler_driver_declaration_usage_and_native_exports', 'source/subsystems/compiler/source-to-psi/driver/declaration_usage_and_native_exports', 0),
    ('compiler_driver_entry_roots_and_product_roster', 'source/subsystems/compiler/source-to-psi/driver/entry_roots_and_product_roster', 0),
    ('compiler_driver_entry_targets_and_contracts', 'source/subsystems/compiler/source-to-psi/driver/entry_targets_and_contracts', 0),
    ('compiler_driver_judge_lowered_source', 'source/subsystems/compiler/source-to-psi/driver/judge_lowered_source', 0),
    ('compiler_driver_layout_scopes_and_unit_table', 'source/subsystems/compiler/source-to-psi/driver/layout_scopes_and_unit_table', 0),
    ('compiler_driver_native_binding_declarations', 'source/subsystems/compiler/source-to-psi/driver/native_binding_declarations', 0),
    ('compiler_driver_native_export_data', 'source/subsystems/compiler/source-to-psi/driver/native_export_data', 0),
    ('compiler_driver_opaque_representations_and_root_grants', 'source/subsystems/compiler/source-to-psi/driver/opaque_representations_and_root_grants', 0),
    ('compiler_driver_parse_source_batch', 'source/subsystems/compiler/source-to-psi/driver/parse_source_batch', 0),
    ('compiler_driver_parsed_files', 'source/subsystems/compiler/source-to-psi/driver/parsed_files', 0),
    ('compiler_driver_policy_exclusions_and_retained_applications', 'source/subsystems/compiler/source-to-psi/driver/policy_exclusions_and_retained_applications', 0),
    ('compiler_driver_product_declarations', 'source/subsystems/compiler/source-to-psi/driver/product_declarations', 0),
    ('compiler_driver_provider_choices', 'source/subsystems/compiler/source-to-psi/driver/provider_choices', 0),
    ('compiler_driver_provider_declarations', 'source/subsystems/compiler/source-to-psi/driver/provider_declarations', 0),
    ('compiler_driver_provider_requests_and_preparation', 'source/subsystems/compiler/source-to-psi/driver/provider_requests_and_preparation', 0),
    ('compiler_driver_provider_settlement', 'source/subsystems/compiler/source-to-psi/driver/provider_settlement', 0),
    ('compiler_driver_registered_tests_and_package_handoff', 'source/subsystems/compiler/source-to-psi/driver/registered_tests_and_package_handoff', 0),
    ('compiler_driver_resolve_and_type', 'source/subsystems/compiler/source-to-psi/driver/resolve_and_type', 0),
    ('compiler_driver_rewrite_analysis', 'source/subsystems/compiler/source-to-psi/driver/rewrite_analysis', 0),
    ('compiler_driver_root_bindings_and_authored_defaults', 'source/subsystems/compiler/source-to-psi/driver/root_bindings_and_authored_defaults', 0),
    ('compiler_driver_stage_source_and_native_bindings', 'source/subsystems/compiler/source-to-psi/driver/stage_source_and_native_bindings', 0),
    ('syntax_trees_to_symbol_resolved_trees', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees', 0),
    ('stage02_assembly', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/assembly', 0),
    ('stage02_authored_selection_ledger', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/authored_selection_ledger', 0),
    ('stage02_blocks_and_spelled_integers', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/blocks_and_spelled_integers', 0),
    ('stage02_body_expression_symbols', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/body_expression_symbols', 0),
    ('stage02_body_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/body_lowering', 0),
    ('stage02_call_selection_and_inference', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/call_selection_and_inference', 0),
    ('stage02_clause_resolution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/clause_resolution', 0),
    ('stage02_conformance_blocks', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/conformance_blocks', 0),
    ('stage02_constants_classification', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/constants_classification', 0),
    ('stage02_constants_normalization', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/constants_normalization', 0),
    ('stage02_constants_uses_and_selections', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/constants_uses_and_selections', 0),
    ('stage02_declaration_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declaration_lowering', 0),
    ('stage02_declaration_targets_and_domains', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declaration_targets_and_domains', 0),
    ('stage02_declared_types', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/declared_types', 0),
    ('stage02_deferred_bodies', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/deferred_bodies', 0),
    ('stage02_domain_and_token_selections', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/domain_and_token_selections', 0),
    ('stage02_generic_data_substitution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/generic_data_substitution', 0),
    ('stage02_machine_equations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/machine_equations', 0),
    ('stage02_machine_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/machine_lowering', 0),
    ('stage02_names', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/names', 0),
    ('stage02_namespace_resolution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/namespace_resolution', 0),
    ('stage02_namespace_validation', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/namespace_validation', 0),
    ('stage02_runtime_callables_and_predicates', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/runtime_callables_and_predicates', 0),
    ('stage02_selections', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/selections', 0),
    ('stage02_service_reaches_and_requirements', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/service_reaches_and_requirements', 0),
    ('stage02_tables', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/tables', 0),
    ('stage02_top_level_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/top_level_declarations', 0),
    ('stage02_trait_defaults', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/trait_defaults', 0),
    ('stage02_type_equations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/type_equations', 0),
    ('stage02_type_reference_resolution', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/type_reference_resolution', 0),
    ('symbol_resolved_trees_to_typed_trees', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees', 0),
    ('typed_trees_to_prepared_typed_trees', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees', 0),
    ('stage03_access_borrow_factory', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/access_borrow_factory', 0),
    ('stage03_applied_callable_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/applied_callable_signatures', 0),
    ('stage03_constructor_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/constructor_applications', 0),
    ('stage03_contracts_and_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/contracts_and_signatures', 0),
    ('stage03_declarations_and_progress', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/declarations_and_progress', 0),
    ('domain_casts_and_queries', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/domain_casts_and_queries', 0),
    ('domain_constraints_and_aliases', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/domain_constraints_and_aliases', 0),
    ('exhaustiveness', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/exhaustiveness', 0),
    ('stage03_items_and_atomics', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/items_and_atomics', 0),
    ('stage03_local_types', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/local_types', 0),
    ('stage03_lowered_expression_index', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/lowered_expression_index', 0),
    ('stage03_package_escapes', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/package_escapes', 0),
    ('stage03_package_fields', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/package_fields', 0),
    ('stage03_package_openings', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/package_openings', 0),
    ('stage03_patterns', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/patterns', 0),
    ('stage03_selections', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/selections', 0),
    ('stage03_type_reference_lowering', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/type_reference_lowering', 0),
    ('stage03_typing_queries', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/typing_queries', 0),
    ('stage03_undeclared_type_names', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/undeclared_type_names', 0),
    ('stage04_applied_conformances', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/applied_conformances', 0),
    ('stage04_applied_implementation_args', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/applied_implementation_args', 0),
    ('stage04_call_sites', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/call_sites', 0),
    ('stage04_callable_binder', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/callable_binder', 0),
    ('stage04_defaults_interrupts_and_math', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/defaults_interrupts_and_math', 0),
    ('stage04_domain_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/domain_applications', 0),
    ('stage04_finite_families_core', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/finite-families', 0),
    ('stage04_finite_families', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/finite_families', 0),
    ('stage04_mathematical_definitions', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/mathematical_definitions', 0),
    ('stage04_preparation_passes', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes', 0),
    ('stage04_provider_methods', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/provider_methods', 0),
    ('stage04_quotients_and_integer_families', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/quotients_and_integer_families', 0),
    ('stage04_reflection_targets', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/reflection_targets', 0),
    ('stage04_requirement_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/requirement_applications', 0),
    ('stage04_specialization_applications', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/specialization_applications', 0),
    ('stage04_specialization_index', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/specialization_index', 0),
    ('stage04_template_copy_validation', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/template_copy_validation', 0),
    ('stage04_type_expression_sites', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/type_expression_sites', 0),
    ('prepared_typed_trees_to_lowered_program', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program', 0),
    ('stage05_access_views', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/access_views', 0),
    ('stage05_array_storage', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/array_storage', 0),
    ('stage05_assembly_and_rejections', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/assembly_and_rejections', 0),
    ('stage05_lowering_body', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/body', 0),
    ('stage05_body_and_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/body_and_signatures', 0),
    ('stage05_body_expressions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/body_expressions', 0),
    ('stage05_byte_observations_and_fixed_bytes', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/byte_observations_and_fixed_bytes', 0),
    ('stage05_bytes_comparisons_and_identity_type', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/bytes_comparisons_and_identity_type', 0),
    ('stage05_call_callback_bindings_and_clause_calls', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/call_callback_bindings_and_clause_calls', 0),
    ('stage05_call_primitives', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/call_primitives', 0),
    ('stage05_call_rigid_and_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/call_rigid_and_signatures', 0),
    ('stage05_call_statements_and_selection', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/call_statements_and_selection', 0),
    ('stage05_callables', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/callables', 0),
    ('stage05_callables_and_abis', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/callables_and_abis', 0),
    ('stage05_calling_and_operators', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/calling_and_operators', 0),
    ('stage05_canonical_packages_and_views', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/canonical_packages_and_views', 0),
    ('stage05_clause_operands_and_logical_inputs', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/clause_operands_and_logical_inputs', 0),
    ('stage05_clause_terms_helpers_and_applied', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/clause_terms_helpers_and_applied', 0),
    ('stage05_clauses_stratum_and_content', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/clauses_stratum_and_content', 0),
    ('stage05_compilation', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/compilation', 0),
    ('stage05_lowering_components', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components', 0),
    ('stage05_components_rankings_and_finish', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/components_rankings_and_finish', 0),
    ('stage05_content_projections', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/content_projections', 0),
    ('stage05_contract_reading', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/contract_reading', 0),
    ('stage05_lowering_core', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/core', 0),
    ('stage05_declare', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/declare', 0),
    ('stage05_domain_predicates_and_numeric_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/domain_predicates_and_numeric_contracts', 0),
    ('stage05_elaboration', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/elaboration', 0),
    ('stage05_expression_binary_and_erased', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/expression_binary_and_erased', 0),
    ('stage05_family_proofs', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/family_proofs', 0),
    ('stage05_float_and_reflection', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/float_and_reflection', 0),
    ('stage05_frame_types_and_join_reads', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/frame_types_and_join_reads', 0),
    ('stage05_inhabitation_places_and_observations', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/inhabitation_places_and_observations', 0),
    ('stage05_interrupts_quotients_and_math_callees', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/interrupts_quotients_and_math_callees', 0),
    ('stage05_logical_clauses_and_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/logical_clauses_and_declarations', 0),
    ('stage05_lower_boundaries_and_suspension', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_boundaries_and_suspension', 0),
    ('stage05_lower_calls_and_places', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_calls_and_places', 0),
    ('stage05_lower_conditions_content_joins', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_conditions_content_joins', 0),
    ('stage05_lowering_control', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_control', 0),
    ('stage05_lower_machine_order_and_ranking', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower_machine_order_and_ranking', 0),
    ('stage05_machine_conformers', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/machine_conformers', 0),
    ('stage05_machine_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/machine_contracts', 0),
    ('stage05_machine_rows_and_witnesses', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/machine_rows_and_witnesses', 0),
    ('stage05_machine_shape_and_components', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/machine_shape_and_components', 0),
    ('stage05_machine_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/machine_signatures', 0),
    ('stage05_mathematics_and_predicates', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/mathematics_and_predicates', 0),
    ('stage05_place_overlap_and_waves', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/place_overlap_and_waves', 0),
    ('stage05_projections_and_identity', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/projections_and_identity', 0),
    ('stage05_publication', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/publication', 0),
    ('stage05_qualifications', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/qualifications', 0),
    ('stage05_rankings_and_theorems', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/rankings_and_theorems', 0),
    ('stage05_references', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/references', 0),
    ('stage05_requirement_applications_and_policy', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/requirement_applications_and_policy', 0),
    ('stage05_resident_and_activation_primitives', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/resident_and_activation_primitives', 0),
    ('stage05_result_lifetimes_and_views', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/result_lifetimes_and_views', 0),
    ('stage05_selection_questions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/selection_questions', 0),
    ('stage05_signature_data_definitions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/signature_data_definitions', 0),
    ('stage05_signature_expressions_and_place_records', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/signature_expressions_and_place_records', 0),
    ('stage05_signature_families_and_functions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/signature_families_and_functions', 0),
    ('stage05_signature_fuel_and_lifted', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/signature_fuel_and_lifted', 0),
    ('stage05_source_layouts', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/source_layouts', 0),
    ('stage05_source_record_realization', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/source_record_realization', 0),
    ('stage05_source_records', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/source_records', 0),
    ('stage05_statements_and_transitions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/statements_and_transitions', 0),
    ('stage05_storage_patterns_and_record_params', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/storage_patterns_and_record_params', 0),
    ('stage05_storage_places_members_and_indices', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/storage_places_members_and_indices', 0),
    ('stage05_storage_shapes_and_witness_stubs', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/storage_shapes_and_witness_stubs', 0),
    ('stage05_storage_views_and_paths', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/storage_views_and_paths', 0),
    ('stage05_sum_disposal_and_selections', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/sum_disposal_and_selections', 0),
    ('stage05_supply_authority_and_boundaries', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/supply_authority_and_boundaries', 0),
    ('stage05_supply_packages_and_providers', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/supply_packages_and_providers', 0),
    ('stage05_supply_services', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/supply_services', 0),
    ('stage05_supply_subjects_and_families', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/supply_subjects_and_families', 0),
    ('stage05_typing_carriers', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_carriers', 0),
    ('stage05_typing_conversions', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_conversions', 0),
    ('stage05_typing_domains', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_domains', 0),
    ('stage05_typing_families', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_families', 0),
    ('stage05_typing_generics', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_generics', 0),
    ('stage05_typing_laws', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_laws', 0),
    ('stage05_typing_quotients', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_quotients', 0),
    ('stage05_typing_values_and_order', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_values_and_order', 0),
    ('lowered_program_to_checked_program', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program', 0),
    ('stage06_arrivals_and_captured_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/arrivals_and_captured_contracts', 0),
    ('stage06_calls_and_storage_check', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/calls', 0),
    ('stage06_control_flow_check', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/control_flow', 0),
    ('stage06_joins_scope', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/control_flow/joins', 0),
    ('stage06_discharge_knowledge_index', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/discharge', 0),
    ('stage06_effects', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/effects', 0),
    ('stage06_effects_check', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/effects_check', 0),
    ('stage06_formation', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/formation', 0),
    ('stage06_obligation_checks', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/obligation_checks', 0),
    ('stage06_obligations', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/obligations', 0),
    ('stage06_proof_reuse_and_oracle', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proof_reuse_and_oracle', 0),
    ('stage06_proof_counterexample', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/counterexample', 0),
    ('stage06_proof_equality', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/equality', 0),
    ('stage06_proof_floats', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/floats', 0),
    ('stage06_proof_known', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/known', 0),
    ('stage06_proof_laws', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/laws', 0),
    ('stage06_proof_ordering', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/ordering', 0),
    ('stage06_proof_search', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/search', 0),
    ('stage06_publication', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/publication', 0),
    ('stage06_reports', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/reports', 0),
    ('stage06_storage', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage', 0),
    ('stage06_storage_places', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places', 0),
    ('stage06_storage_backing', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/backing', 0),
    ('stage06_storage_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/bindings', 0),
    ('stage06_storage_establishment', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/establishment', 0),
    ('stage06_storage_lifecycle', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/lifecycle', 0),
    ('stage06_storage_loans', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/loans', 0),
    ('stage06_storage_log', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/log', 0),
    ('stage06_storage_omission', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/omission', 0),
    ('stage06_storage_reaching', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/reaching', 0),
    ('stage06_storage_reads', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/reads', 0),
    ('stage06_storage_structure', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/structure', 0),
    ('stage06_storage_views', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/storage_places/views', 0),
    ('stage06_verdict', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/verdict', 0),
    ('stage06_verdict_checks', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/verdict_checks', 0),
    ('stage06_verdict_publication', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/verdict_publication', 0),
    ('compiler_psi_to_native', 'source/subsystems/compiler/psi-to-native', 0),
    ('psi_to_native_verification', 'source/subsystems/compiler/psi-to-native/verification', 0),
    ('psi_program_identity', 'source/subsystems/compiler/psi/identities/program', 0),
    ('native_intrinsics', 'source/subsystems/compiler/psi-to-native/targets/intrinsics', 0),
    ('backend_behavior_exclusions', 'source/subsystems/compiler/psi-to-native/verification/behavior-exclusions', 0),
    ('component_description', 'source/subsystems/compiler/psi-to-native/verification/component-description', 0),
    ('component_description_retained_plan', 'source/subsystems/compiler/psi-to-native/verification/component-description/retained_plan', 0),
    ('bound_installations', 'source/subsystems/compiler/psi-to-native/verification/installation-admission/bound-installations', 0),
    ('installation_admission', 'source/subsystems/compiler/psi-to-native/verification/installation-admission', 0),
    ('installation_conditions', 'source/subsystems/compiler/psi-to-native/verification/installation-admission/conditions', 0),
    ('installation_admission_selected_control_and_spills', 'source/subsystems/compiler/psi-to-native/verification/installation-admission/selected_control_and_spills', 0),
    ('installation_admission_selected_expressions', 'source/subsystems/compiler/psi-to-native/verification/installation-admission/selected_expressions', 0),
    ('psi_to_native_isa_conformance', 'source/subsystems/compiler/psi-to-native/verification/isa-conformance', 0),
    ('native_binding_admission', 'source/subsystems/compiler/psi-to-native/verification/native-bindings', 0),
    ('backend_numeric_intrinsics', 'source/subsystems/compiler/psi-to-native/verification/numeric-intrinsics', 0),
    ('provider_admission_access_lifecycles', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/access_lifecycles', 0),
    ('terminal_authority_receipts', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/authority', 0),
    ('provider_admission_authority_review', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/authority_review', 0),
    ('provider_admission_review_context', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/authority_review_context', 0),
    ('native_provider_admission', 'source/subsystems/compiler/psi-to-native/verification/provider-admission', 0),
    ('provider_admission_call_validation', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/call_validation', 0),
    ('provider_admission_callback_entries', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/callback_entries', 0),
    ('provider_cohorts', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/cohorts', 0),
    ('provider_admission_external_mechanisms', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/external_mechanisms', 0),
    ('provider_admission_fixed_activations', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/fixed_activations', 0),
    ('provider_admission_host_import_policies', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/host_import_policies', 0),
    ('provider_admission_installed_interrupt_helpers', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/installed_interrupt_helpers', 0),
    ('provider_admission_isolated_execution', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/isolated_execution', 0),
    ('provider_admission_policy_catalog', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/policy_catalog', 0),
    ('provider_admission_installation_and_bindings', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/provider_installation_and_bindings', 0),
    ('provider_stack_contribution', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/same-stack', 0),
    ('provider_admission_settlement_and_installation', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/settlement_and_installation', 0),
    ('provider_admission_source_evaluated_bindings', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/source_evaluated_bindings', 0),
    ('provider_admission_source_imports', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/source_imports', 0),
    ('provider_admission_static_interrupts', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/static_interrupts', 0),
    ('provider_admission_task_activations', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/task_activations', 0),
    ('provider_admission_terminal_authority_policy', 'source/subsystems/compiler/psi-to-native/verification/provider-admission/terminal_authority_policy', 0),
    ('provider_correspondence', 'source/subsystems/compiler/psi-to-native/verification/provider-correspondence', 0),
    ('backend_direct_boundaries', 'source/subsystems/compiler/psi-to-native/verification/provider-correspondence/direct-boundaries', 0),
    ('published_object_verification', 'source/subsystems/compiler/psi-to-native/verification/published-objects', 0),
    ('runtime_publication', 'source/subsystems/compiler/psi-to-native/verification/runtime-publication', 0),
    ('psi_to_native_stage_validators', 'source/subsystems/compiler/psi-to-native/verification/stage-validators', 0),
    ('backend_target_providers', 'source/subsystems/compiler/psi-to-native/verification/target-providers', 0),
    ('omega_interpreter', 'source/subsystems/interpreter', 0),
    ('omega_package_manager', 'source/subsystems/package-manager', 0),
    ('omega_bignum', 'source/foundation/bignum', 0),
    ('wire', 'source/foundation/wire', 0),
    ('allocate_ipra', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/ipra', 0),
    ('backend_calling_conventions', 'source/subsystems/compiler/psi-to-native/targets/calling-conventions', 0),
    ('backend_image_emission', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission', 0),
    ('backend_isa_aarch64', 'source/subsystems/compiler/psi-to-native/targets/isa-aarch64', 0),
    ('backend_isa_x86_64', 'source/subsystems/compiler/psi-to-native/targets/isa-x86_64', 0),
    ('backend_native_artifact', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact', 0),
    ('backend_register_model', 'source/subsystems/compiler/psi-to-native/targets/register-model', 0),
    ('backend_target', 'source/subsystems/compiler/psi-to-native/targets/target', 0),
    ('backend_target_aarch64', 'source/subsystems/compiler/psi-to-native/targets/target-aarch64', 0),
    ('backend_target_x86_64', 'source/subsystems/compiler/psi-to-native/targets/target-x86_64', 0),
    ('backend_wasm', 'source/subsystems/compiler/psi-to-native/wasm', 0),
    ('backend_wasm_emit_and_component_wrap', 'source/subsystems/compiler/psi-to-native/wasm/emit_and_component_wrap', 0),
    ('backend_wasm_lower_function_and_coroutine', 'source/subsystems/compiler/psi-to-native/wasm/lower_function_and_coroutine', 0),
    ('body_encoding', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/body-encoding', 0),
    ('build_input_trees', 'source/subsystems/compiler/build/inputs/trees', 0),
    ('build_inputs_declarations_and_library', 'source/subsystems/compiler/build/inputs/build-declarations-and-library', 0),
    ('build_planning', 'source/subsystems/compiler/build/planning', 0),
    ('cli_argument_policies', 'source/application/cli_argument_policies', 0),
    ('cli_subcommand_arguments', 'source/application/cli_subcommand_arguments', 0),
    ('compiler_build_inputs_anonymous_owner', 'source/subsystems/compiler/build/inputs/anonymous-owner', 0),
    ('control_graph', 'source/subsystems/compiler/psi/semantics/control-graph', 0),
    ('encoding_admission_jump_threading', 'source/subsystems/compiler/psi-to-native/representations/machine-code/encoding-admission/jump_threading', 0),
    ('encoding_and_layout', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout', 0),
    ('encoding_and_layout_body_object_pools', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/body_object_pools', 0),
    ('encoding_and_layout_code_and_entry_layout', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/code_and_entry_layout', 0),
    ('encoding_and_layout_entry_encoders', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/entry_encoders', 0),
    ('encoding_and_layout_fixed_activations', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/fixed_activations', 0),
    ('encoding_and_layout_import_and_internet_entries', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/import_and_internet_entries', 0),
    ('encoding_and_layout_text_section_and_imports', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/text_section_and_imports', 0),
    ('encoding_and_layout_x86_peephole', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/x86_peephole', 0),
    ('execution_policy', 'source/application/execution_policy', 0),
    ('exit_contract', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/exit-contract', 0),
    ('fixed_activation_entries', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/fixed_activation_entries', 0),
    ('fragment_emission', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/fragment-emission', 0),
    ('frame_admission', 'source/subsystems/compiler/psi-to-native/representations/machine-code/frame-admission', 0),
    ('frame_application', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/frame-application', 0),
    ('image_emission_body_footprint', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/body_footprint', 0),
    ('image_emission_boundary_result_and_bytes', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/boundary_result_and_bytes', 0),
    ('image_emission_completion_receipts', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/completion_receipts', 0),
    ('image_emission_component_object_and_shared', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/component_object_and_shared', 0),
    ('image_emission_dynamic_elf', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/dynamic_elf', 0),
    ('image_emission_entry_effects', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/entry_effects', 0),
    ('image_emission_function_fragment_production', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/function_fragment_production', 0),
    ('image_emission_hosted_boundary_settlements', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_boundary_settlements', 0),
    ('image_emission_hosted_entry_storage', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_entry_storage', 0),
    ('image_emission_hosted_program', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_program', 0),
    ('image_emission_hosted_receiver_custody', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_receiver_custody', 0),
    ('image_emission_hosted_receiver_instructions', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_receiver_instructions', 0),
    ('image_emission_hosted_unit_entry', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_unit_entry', 0),
    ('image_emission_hosted_unit_stacks', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/hosted_unit_stacks', 0),
    ('image_emission_installed_stack', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/installed_stack', 0),
    ('image_emission_internal_calls', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/internal_calls', 0),
    ('image_emission_layout_selections', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/layout_selections', 0),
    ('image_emission_object_carriers_and_faults', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/object_carriers_and_faults', 0),
    ('image_emission_physical_entry', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/physical_entry', 0),
    ('image_emission_port_effects', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/port_effects', 0),
    ('image_emission_private_entry_origin', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/private_entry_origin', 0),
    ('image_emission_private_object_composition', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/private_object_composition', 0),
    ('image_emission_published_entry_bytes', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/published_entry_bytes', 0),
    ('image_emission_runtime_scalar_custody', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/runtime_scalar_custody', 0),
    ('image_emission_stack_and_custody', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/stack_and_custody', 0),
    ('image_emission_stack_demand', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/stack_demand', 0),
    ('image_emission_structural_validation', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/structural_validation', 0),
    ('image_macho', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-macho', 0),
    ('image_pe', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-pe', 0),
    ('interpreter_atomics_and_call_args', 'source/subsystems/interpreter/atomics-and-call-args', 0),
    ('interpreter_byte_sequences', 'source/subsystems/interpreter/byte-sequences', 0),
    ('interpreter_host_imports', 'source/subsystems/interpreter/host/host-imports', 0),
    ('interpreter_host_numerics', 'source/subsystems/interpreter/host/numerics', 0),
    ('interpreter_memory_extents', 'source/subsystems/interpreter/memory-extents', 0),
    ('interpreter_numeric_imports', 'source/subsystems/interpreter/numeric-imports', 0),
    ('interpreter_storage_access', 'source/subsystems/interpreter/storage-access', 0),
    ('native_artifact_abi_and_artifact_validation', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/abi_and_artifact_validation', 0),
    ('native_artifact_emission_and_identity', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/artifact_emission_and_identity', 0),
    ('native_artifact_foreign_calls', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/foreign_calls', 0),
    ('native_artifact_internal_and_fragment_custody', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/internal_and_fragment_custody', 0),
    ('native_artifact_operator_applications', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/operator_applications', 0),
    ('native_artifact_physical_hashing_and_projection', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/physical_hashing_and_projection', 0),
    ('native_artifact_provider_custody', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/provider_custody', 0),
    ('native_artifact_provider_replay_and_scope', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/provider_replay_and_scope', 0),
    ('native_artifact_provisions_and_fragments', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/native-artifact/provisions_and_fragments', 0),
    ('native_driver_callback_thunks', 'source/subsystems/compiler/psi-to-native/driver/callback_thunks', 0),
    ('native_driver_compile_body_and_observations', 'source/subsystems/compiler/psi-to-native/driver/compile_body_and_observations', 0),
    ('native_driver_component_settlement', 'source/subsystems/compiler/psi-to-native/driver/component_settlement', 0),
    ('native_driver_component_suppliers', 'source/subsystems/compiler/psi-to-native/driver/component_suppliers', 0),
    ('native_driver_dispatch_and_runtime', 'source/subsystems/compiler/psi-to-native/driver/driver_dispatch_and_runtime', 0),
    ('native_driver_handler_order', 'source/subsystems/compiler/psi-to-native/driver/handler_order', 0),
    ('native_driver_image_and_callables', 'source/subsystems/compiler/psi-to-native/driver/image_and_callables', 0),
    ('native_driver_inputs_and_suppliers', 'source/subsystems/compiler/psi-to-native/driver/inputs_and_suppliers', 0),
    ('native_driver_installation_inputs', 'source/subsystems/compiler/psi-to-native/driver/installation_inputs', 0),
    ('native_driver_psi_to_native_facade', 'source/subsystems/compiler/psi-to-native/driver/psi-to-native-facade', 0),
    ('native_encoding_admission', 'source/subsystems/compiler/psi-to-native/representations/machine-code/encoding-admission', 0),
    ('native_image', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image', 0),
    ('native_image_elf', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/image-elf', 0),
    ('omega_record_storage', 'source/foundation/record-storage', 0),
    ('omega_source_text', 'source/foundation/source-text', 0),
    ('ordinary_layout_and_fallthrough', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/ordinary-layout-and-fallthrough', 0),
    ('package_manager_local_capture_policy_and_identity', 'source/subsystems/package-manager/local-capture-policy-and-identity', 0),
    ('package_manager_lockfile_primitives', 'source/subsystems/package-manager/lockfile', 0),
    ('package_manager_review_build_session', 'source/subsystems/package-manager/review/build_session', 0),
    ('package_manager_review_compare', 'source/subsystems/package-manager/review/compare', 0),
    ('package_manager_review_inspect', 'source/subsystems/package-manager/review/inspect', 0),
    ('package_manager_source_acquisition_local', 'source/subsystems/package-manager/source-acquisition-local', 0),
    ('package_manager_transaction_review_and_state', 'source/subsystems/package-manager/transaction-review-and-state', 0),
    ('package_review_decision', 'source/subsystems/package-manager/review/decision', 0),
    ('pgo_layout', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/pgo-layout', 0),
    ('pm_bundled_build_store', 'source/subsystems/package-manager/bundled-build-store', 0),
    ('pm_dependency_declarations_edit', 'source/subsystems/package-manager/dependency-declarations-edit', 0),
    ('pm_dependency_graph_reconcile', 'source/subsystems/package-manager/dependency-graph-reconcile', 0),
    ('pm_project_services_and_command_state', 'source/subsystems/package-manager/project-services-and-command-state', 0),
    ('pm_publication_transaction', 'source/subsystems/package-manager/publication-transaction', 0),
    ('pm_reviewed_host_packages', 'source/subsystems/package-manager/reviewed-host-packages', 0),
    ('proof_admission_integer_bounds_and_open_terms', 'source/subsystems/compiler/psi/semantics/proofs/bounded/integer_bounds_and_open_terms', 0),
    ('psi_application_identity', 'source/subsystems/compiler/psi/identities/applications', 0),
    ('psi_artifact_codec', 'source/subsystems/compiler/psi/artifact/codec', 0),
    ('psi_artifact_wire', 'source/subsystems/compiler/psi/artifact/wire', 0),
    ('psi_callable_encoding', 'source/subsystems/compiler/psi/artifact/callable-encoding', 0),
    ('psi_declaration_encoding', 'source/subsystems/compiler/psi/artifact/declaration-encoding', 0),
    ('psi_default_integer_layouts', 'source/subsystems/compiler/psi/semantics/default-integer-layouts', 0),
    ('psi_effect_contracts', 'source/subsystems/compiler/psi/machines/effect-contracts', 0),
    ('psi_optimization_selections', 'source/subsystems/compiler/psi/artifact/optimization-selections', 0),
    ('psi_publication_records', 'source/subsystems/compiler/psi/artifact/publication', 0),
    ('psi_semantics_module_analyses', 'source/subsystems/compiler/psi/semantics/module-analyses', 0),
    ('psi_tokens', 'source/subsystems/compiler/source-to-psi/representations/tokens', 0),
    ('resolve_layout_and_views', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/resolve_layout_and_views', 0),
    ('selected_aegraph_dp_extract', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-dp-extract', 0),
    ('admitted_native_inputs_to_abstract_operations', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations', 0),
    ('admit_abstract_lowering', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/abstract-lowering', 0),
    ('admit_callback_storage_and_signatures', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/callback-storage-and-signatures', 0),
    ('admit_calling_policy_plans', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/calling-policy-plans', 0),
    ('admit_calling_policy_selection', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/calling-policy-selection', 0),
    ('admit_folded_entry_and_settlements', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/folded-entry-and-settlements', 0),
    ('admit_machine_and_scalar_lowering', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/machine-and-scalar-lowering', 0),
    ('admit_native_execution_and_exports', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/native-execution-and-exports', 0),
    ('admit_program_entry', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/program-entry', 0),
    ('admit_provider_rows_and_review', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/provider-rows-and-review', 0),
    ('admit_scalar_completion_and_custody', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/scalar-completion-and-custody', 0),
    ('admit_selected_input_and_loop_lengths', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/selected-input-and-loop-lengths', 0),
    ('admit_storage_lowering', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/storage-lowering', 0),
    ('admit_target_supply', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/target-supply', 0),
    ('native_execution_reach', 'source/subsystems/compiler/psi-to-native/representations/target-bound-program/execution-reach', 0),
    ('native_execution_scope', 'source/subsystems/compiler/psi-to-native/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/execution-scope', 0),
    ('backend_target_lowering', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering', 0),
    ('backend_target_lowering_dense_id_tables', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/dense_id_tables', 0),
    ('backend_target_lowering_function_signature_and_abi', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/function_signature_and_abi', 0),
    ('backend_target_lowering_preparation', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/preparation', 0),
    ('backend_target_lowering_structural_layout', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/structural_layout', 0),
    ('target_lowering_boundary_custody_and_writes', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/boundary_custody_and_writes', 0),
    ('target_lowering_control_flow_and_calls', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/control_flow_and_calls', 0),
    ('target_lowering_floats_scalars_and_interrupts', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/floats_scalars_and_interrupts', 0),
    ('target_lowering_observations_and_references', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/observations_and_references', 0),
    ('target_lowering_origins_interrupts_and_borrows', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/origins_interrupts_and_borrows', 0),
    ('target_lowering_unit_stores_and_case', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/unit_stores_and_case', 0),
    ('selected_slp_vectorize', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/slp_vectorize', 0),
    ('backend_instruction_selection', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection', 0),
    ('aggregate_array_and_zeroed_inputs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/aggregate_array_and_zeroed_inputs', 0),
    ('arithmetic_policies_and_shifts', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/arithmetic_policies_and_shifts', 0),
    ('auto_vectorize', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/auto_vectorize', 0),
    ('boolean_branch_fusion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/boolean_branch_fusion', 0),
    ('boolean_value_and_conversion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/boolean_value_and_conversion', 0),
    ('byte_concat_and_owner_inputs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/byte_concat_and_owner_inputs', 0),
    ('bytes_view_homes_and_extent', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/bytes_view_homes_and_extent', 0),
    ('call_abi_input_site_and_owned', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/call_abi_input_site_and_owned', 0),
    ('call_marshaling_and_dispatch', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/call_marshaling_and_dispatch', 0),
    ('control_flow_and_terminators', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/control_flow_and_terminators', 0),
    ('edge_transfer_addresses_and_refs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/edge_transfer_addresses_and_refs', 0),
    ('edge_transfer_construction', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/edge_transfer_construction', 0),
    ('edge_transfer_descriptors', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/edge_transfer_descriptors', 0),
    ('float_constant_hoist', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/float_constant_hoist', 0),
    ('forward_fixed_views', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/forward_fixed_views', 0),
    ('ieee_float_arithmetic', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/ieee_float_arithmetic', 0),
    ('interrupt_installation_guards', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/interrupt_installation_guards', 0),
    ('jump_contraction', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/jump_contraction', 0),
    ('local_slot_forwarding', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/local_slot_forwarding', 0),
    ('memory_atomics_and_accessors', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/memory_atomics_and_accessors', 0),
    ('packed_simd_and_crypto_lowering', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/packed_simd_and_crypto_lowering', 0),
    ('place_aliasing', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/place_aliasing', 0),
    ('primitive_local_and_case_edge_transfers', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/primitive_local_and_case_edge_transfers', 0),
    ('reference_and_record_inputs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/reference_and_record_inputs', 0),
    ('scalar_array_and_value_transport', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scalar_array_and_value_transport', 0),
    ('scoped_ranges', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scoped_ranges', 0),
    ('scoped_ranges_relations_and_queries', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/scoped_ranges_relations_and_queries', 0),
    ('selection_constraints_and_inputs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/selection_constraints_and_inputs', 0),
    ('shared_parameters', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/shared_parameters', 0),
    ('shifted_alu_fusion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/shifted_alu_fusion', 0),
    ('slp_vectorize', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/slp_vectorize', 0),
    ('static_interrupts_and_foreign_abi', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/static_interrupts_and_foreign_abi', 0),
    ('storage_aliasing_and_leaf_copy', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/storage_aliasing_and_leaf_copy', 0),
    ('storage_and_arrival_inputs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/storage_and_arrival_inputs', 0),
    ('structural_records_arrays_and_runs', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_records_arrays_and_runs', 0),
    ('structural_references_and_descriptors', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_references_and_descriptors', 0),
    ('structural_scalars_and_bitfields', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_scalars_and_bitfields', 0),
    ('structural_storage_and_activation', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_storage_and_activation', 0),
    ('structural_subslice_and_concat', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_subslice_and_concat', 0),
    ('structural_views_literals_and_writes', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_views_literals_and_writes', 0),
    ('structural_zero_fill_and_tags', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/structural_zero_fill_and_tags', 0),
    ('transport_backings_and_params', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/transport_backings_and_params', 0),
    ('transport_forwarding_and_contraction', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/transport_forwarding_and_contraction', 0),
    ('view_descriptor_loads', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/view_descriptor_loads', 0),
    ('wide_integer_arithmetic_and_shifts', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/wide_integer_arithmetic_and_shifts', 0),
    ('wide_integer_storage_and_abi', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/wide_integer_storage_and_abi', 0),
    ('selected_instruction_operations', 'source/subsystems/compiler/psi-to-native/representations/selected-instructions/operations', 0),
    ('selected_instructions_to_selected_instructions', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions', 0),
    ('address_mode_fold', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/address-mode-fold', 0),
    ('block_promotion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/block-promotion', 0),
    ('block_state', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/block-state', 0),
    ('call_inlining', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/call-inlining', 0),
    ('cleanup', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/cleanup', 0),
    ('cleanup_passes', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/cleanup-passes', 0),
    ('dead_compare_admission', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/dead-compare-admission', 0),
    ('encoded_scalar_specialization', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/encoded-scalar-specialization', 0),
    ('external_coalescing', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/external-coalescing', 0),
    ('flag_ccmp_addr_cse', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/flag-ccmp-addr-cse', 0),
    ('if_convert', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/if-convert', 0),
    ('licm', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/licm', 0),
    ('licm_and_slot_analysis', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/licm-and-slot-analysis', 0),
    ('load_forwarding_and_dead_compare', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/load-forwarding-and-dead-compare', 0),
    ('packed_inst_promotion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/packed-inst-promotion', 0),
    ('pair_memory_and_cleanup', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/pair-memory-and-cleanup', 0),
    ('pressure_order', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/pressure-order', 0),
    ('scalar_float_promotion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/scalar-float-promotion', 0),
    ('scalar_immediates', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/scalar-immediates', 0),
    ('selected_address_cse', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/address-cse', 0),
    ('selected_address_fold_and_state', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/address-fold-and-state', 0),
    ('selected_aegraph_bridge', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-bridge', 0),
    ('selected_aegraph_egraph', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-egraph', 0),
    ('selected_aegraph_rewrites', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-rewrites', 0),
    ('selected_ccmp', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/ccmp', 0),
    ('selected_constant_condition_rewrites', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/constant-condition-rewrites', 0),
    ('selected_copy_and_extension_rewrites', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/copy-and-extension-rewrites', 0),
    ('selected_flag_reuse', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/flag-reuse', 0),
    ('selected_literal_fold_rewrites', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/literal-fold-rewrites', 0),
    ('selected_pair_memory', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/pair-memory', 0),
    ('selected_strength_reduce', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/strength-reduce', 0),
    ('selected_structural_and_progress', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/structural-and-progress', 0),
    ('slot_analysis', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/slot-analysis', 0),
    ('strength_reduce_and_cleanup', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/strength-reduce-and-cleanup', 0),
    ('vec256_promotion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/vec256-promotion', 0),
    ('vector_promotion', 'source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/vector-promotion', 0),
    ('selected_instructions_to_bound_framed_machine', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine', 0),
    ('cold_call_split', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/cold-call-split', 0),
    ('fixed_view_copy_recovery', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/fixed-view-copy-recovery', 0),
    ('home_assignment', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/home-assignment', 0),
    ('native03_call_plans', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/call-plans', 0),
    ('native03_fixed_occurrences', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/fixed-occurrences', 0),
    ('native03_origins_and_returns', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/origins-and-returns', 0),
    ('native_entry_planning', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning', 0),
    ('native_stage03_frame_layout', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/frame-layout', 0),
    ('native_stage03_frame_protocol', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/frame-protocol', 0),
    ('post_allocation_manifest', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/post-allocation-manifest', 0),
    ('post_allocation_opt', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/post-allocation-opt', 0),
    ('preservation_compute', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/preservation-compute', 0),
    ('runtime_spill_recovery', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-spill-recovery', 0),
    ('runtime_spill_selection', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-spill-selection', 0),
    ('runtime_spill_slots', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-spill-slots', 0),
    ('runtime_spill_spans', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-spill-spans', 0),
    ('runtime_spill_uses', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-spill-uses', 0),
    ('stage03_pressure_rematerialization', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/pressure-rematerialization', 0),
    ('stage03_runtime_rematerialization', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-rematerialization', 0),
    ('stage03_runtime_split', 'source/subsystems/compiler/psi-to-native/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/runtime-split', 0),
    ('source_admission', 'source/subsystems/compiler/source-to-psi/representations/source-files/custody', 0),
    ('source_acquisition_selection', 'source/subsystems/package-manager/source-acquisition', 0),
    ('source_lexer_literals', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens/literals', 0),
    ('source_parser_expressions', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/expressions', 0),
    ('source_parser_token_input', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/token_input', 0),
    ('stage01_assembly_and_signatures', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/assembly_and_signatures', 0),
    ('stage01_contracts', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/contracts', 0),
    ('stage01_data_and_domain_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/data_and_domain_declarations', 0),
    ('stage01_declarations', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/declarations', 0),
    ('stage01_domain_propositions_and_namespaces', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/domain_propositions_and_namespaces', 0),
    ('stage01_file_qualifiers', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/file_qualifiers', 0),
    ('stage01_machines_and_math_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/machines_and_math_bindings', 0),
    ('stage01_operators_and_postfix', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/operators_and_postfix', 0),
    ('stage01_parameters_and_properties', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/parameters_and_properties', 0),
    ('stage01_pattern_bindings', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/pattern_bindings', 0),
    ('stage01_pattern_rows', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/pattern_rows', 0),
    ('stage01_patterns_and_membership', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/patterns_and_membership', 0),
    ('stage01_statements_and_transitions', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/statements_and_transitions', 0),
    ('stage01_types_and_cast_entries', 'source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/types_and_cast_entries', 0),
    ('stage04_const_value_substitution', 'source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/const_value_substitution', 0),
    ('stage05_typing_types', 'source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/typing_types', 0),
    ('stage06_proof_arithmetic', 'source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/arithmetic', 0),
    ('syntax_trees_text', 'source/subsystems/compiler/source-to-psi/representations/syntax-trees', 0),
    ('sync_model', 'source/subsystems/compiler/psi/semantics/sync-model', 0),
    ('text_placement_validation', 'source/subsystems/compiler/psi-to-native/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/text_placement_validation', 0),
    ('typed_trees_const_eval_and_canonical', 'source/subsystems/compiler/source-to-psi/representations/typed-trees/const_eval_and_canonical', 0),
    ('system', 'source/library/system', 2),
    ('omega_language_core', 'source/library/core', 1),
)
CLI_DEPENDENCIES = {
    'omega': ('backend_target', 'build_input_trees', 'build_inputs_declarations_and_library',
        'build_planning', 'cli_argument_policies', 'cli_subcommand_arguments', 'compiler_build_inputs_anonymous_owner', 'compiler_foundation',
        'compiler_psi', 'compiler_psi_to_native', 'compiler_source_to_psi',
        'execution_policy', 'omega_bignum', 'omega_interpreter', 'omega_package_manager',
        'omega_source', 'package_manager_local_capture_policy_and_identity', 'pm_bundled_build_store',
        'psi_artifact_codec', 'psi_artifact_wire', 'psi_publication_records', 'source_admission', 'source_acquisition_selection',
        'system', 'wire',),
    'compiler_foundation': ('wire',),
    'compiler_psi': ('compiler_foundation', 'omega_source_text', 'psi_default_integer_layouts', 'psi_semantics_module_analyses', 'wire',),
    'compiler_compile_time_fixed_layouts_reflection': ('compiler_psi',),
    'compiler_compile_time_fixed_layouts_schema': (),
    'compiler_source_to_psi': ('compiler_compile_time_fixed_layouts_reflection', 'compiler_compile_time_fixed_layouts_schema',
        'compiler_foundation', 'compiler_psi',
        'omega_bignum', 'omega_source', 'proof_admission_integer_bounds_and_open_terms',
        'psi_application_identity', 'psi_artifact_codec', 'psi_artifact_wire', 'psi_declaration_encoding',
        'psi_publication_records', 'psi_tokens', 'source_lexer_literals', 'source_parser_expressions', 'source_parser_token_input',
        'stage01_assembly_and_signatures', 'stage01_contracts', 'stage01_data_and_domain_declarations', 'stage01_declarations',
        'stage01_domain_propositions_and_namespaces', 'stage01_file_qualifiers', 'stage01_machines_and_math_bindings', 'stage01_parameters_and_properties',
        'stage01_statements_and_transitions', 'stage01_types_and_cast_entries',
        'stage04_const_value_substitution', 'stage05_typing_types',
        'stage06_proof_arithmetic', 'source_to_psi_driver', 'syntax_trees_to_symbol_resolved_trees', 'symbol_resolved_trees_to_typed_trees', 'typed_trees_to_prepared_typed_trees', 'prepared_typed_trees_to_lowered_program', 'lowered_program_to_checked_program', 'checked_program_to_psi', 'sync_model', 'syntax_trees_text', 'system', 'typed_trees_const_eval_and_canonical',),
    'source_to_psi_driver': ('compiler_driver_advisories', 'compiler_driver_authored_requests', 'compiler_driver_build_imports_and_source_activation', 'compiler_driver_compile_build', 'compiler_driver_compile_product', 'compiler_driver_core_store', 'compiler_driver_declaration_usage_and_native_exports', 'compiler_driver_entry_roots_and_product_roster', 'compiler_driver_entry_targets_and_contracts', 'compiler_driver_judge_lowered_source', 'compiler_driver_layout_scopes_and_unit_table', 'compiler_driver_native_binding_declarations', 'compiler_driver_native_export_data', 'compiler_driver_opaque_representations_and_root_grants', 'compiler_driver_parse_source_batch', 'compiler_driver_parsed_files', 'compiler_driver_policy_exclusions_and_retained_applications', 'compiler_driver_product_declarations', 'compiler_driver_provider_choices', 'compiler_driver_provider_declarations', 'compiler_driver_provider_requests_and_preparation', 'compiler_driver_provider_settlement', 'compiler_driver_registered_tests_and_package_handoff', 'compiler_driver_resolve_and_type', 'compiler_driver_rewrite_analysis', 'compiler_driver_root_bindings_and_authored_defaults', 'compiler_driver_stage_source_and_native_bindings',),
    'source_files': (),
    'compiler_build_inputs_core_artifact_store': ('wire',),
    'omega_diagnostics': ('omega_source_text', 'wire',),
    'compiler_driver_advisories': (),
    'compiler_driver_authored_requests': (),
    'compiler_driver_build_imports_and_source_activation': (),
    'compiler_driver_compile_build': (),
    'compiler_driver_compile_product': (),
    'compiler_driver_core_store': (),
    'compiler_driver_declaration_usage_and_native_exports': (),
    'compiler_driver_entry_roots_and_product_roster': (),
    'compiler_driver_entry_targets_and_contracts': ('compiler_foundation', 'wire',),
    'compiler_driver_judge_lowered_source': (),
    'compiler_driver_layout_scopes_and_unit_table': (),
    'compiler_driver_native_binding_declarations': (),
    'compiler_driver_native_export_data': (),
    'compiler_driver_opaque_representations_and_root_grants': (),
    'compiler_driver_parse_source_batch': ('compiler_build_inputs_core_artifact_store', 'compiler_driver_advisories', 'omega_diagnostics', 'source_files', 'wire',),
    'compiler_driver_parsed_files': ('syntax_trees_text',),
    'compiler_driver_policy_exclusions_and_retained_applications': (),
    'compiler_driver_product_declarations': (),
    'compiler_driver_provider_choices': (),
    'compiler_driver_provider_declarations': (),
    'compiler_driver_provider_requests_and_preparation': (),
    'compiler_driver_provider_settlement': (),
    'compiler_driver_registered_tests_and_package_handoff': (),
    'compiler_driver_resolve_and_type': (),
    'compiler_driver_rewrite_analysis': (),
    'compiler_driver_root_bindings_and_authored_defaults': (),
    'compiler_driver_stage_source_and_native_bindings': (),
    'syntax_trees_to_symbol_resolved_trees': ('stage02_assembly', 'stage02_authored_selection_ledger', 'stage02_blocks_and_spelled_integers', 'stage02_body_expression_symbols', 'stage02_body_lowering', 'stage02_call_selection_and_inference', 'stage02_clause_resolution', 'stage02_conformance_blocks', 'stage02_constants_classification', 'stage02_constants_normalization', 'stage02_constants_uses_and_selections', 'stage02_declaration_lowering', 'stage02_declaration_targets_and_domains', 'stage02_declared_types', 'stage02_deferred_bodies', 'stage02_domain_and_token_selections', 'stage02_generic_data_substitution', 'stage02_machine_equations', 'stage02_machine_lowering', 'stage02_names', 'stage02_namespace_resolution', 'stage02_namespace_validation', 'stage02_runtime_callables_and_predicates', 'stage02_selections', 'stage02_service_reaches_and_requirements', 'stage02_tables', 'stage02_top_level_declarations', 'stage02_trait_defaults', 'stage02_type_equations', 'stage02_type_reference_resolution',),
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
    'stage02_declared_types': (),
    'stage02_deferred_bodies': (),
    'stage02_domain_and_token_selections': (),
    'stage02_generic_data_substitution': (),
    'stage02_machine_equations': (),
    'stage02_machine_lowering': (),
    'stage02_names': (),
    'stage02_namespace_resolution': (),
    'stage02_namespace_validation': (),
    'stage02_runtime_callables_and_predicates': (),
    'stage02_selections': (),
    'stage02_service_reaches_and_requirements': (),
    'stage02_tables': (),
    'stage02_top_level_declarations': (),
    'stage02_trait_defaults': (),
    'stage02_type_equations': (),
    'stage02_type_reference_resolution': (),
    'symbol_resolved_trees_to_typed_trees': ('stage03_access_borrow_factory', 'stage03_applied_callable_signatures', 'stage03_constructor_applications', 'stage03_contracts_and_signatures', 'stage03_declarations_and_progress', 'domain_casts_and_queries', 'domain_constraints_and_aliases', 'exhaustiveness', 'stage03_items_and_atomics', 'stage03_local_types', 'stage03_lowered_expression_index', 'stage03_package_escapes', 'stage03_package_fields', 'stage03_package_openings', 'stage03_patterns', 'stage03_selections', 'stage03_type_reference_lowering', 'stage03_typing_queries', 'stage03_undeclared_type_names',),
    'typed_trees_to_prepared_typed_trees': ('stage04_applied_conformances', 'stage04_applied_implementation_args', 'stage04_call_sites', 'stage04_callable_binder', 'stage04_const_value_substitution', 'stage04_defaults_interrupts_and_math', 'stage04_domain_applications', 'stage04_finite_families_core', 'stage04_finite_families', 'stage04_mathematical_definitions', 'stage04_preparation_passes', 'stage04_provider_methods', 'stage04_quotients_and_integer_families', 'stage04_reflection_targets', 'stage04_requirement_applications', 'stage04_specialization_applications', 'stage04_specialization_index', 'stage04_template_copy_validation', 'stage04_type_expression_sites',),
    'stage03_access_borrow_factory': (),
    'stage03_applied_callable_signatures': (),
    'stage03_constructor_applications': (),
    'stage03_contracts_and_signatures': (),
    'stage03_declarations_and_progress': ('compiler_foundation',),
    'domain_casts_and_queries': (),
    'domain_constraints_and_aliases': (),
    'exhaustiveness': (),
    'stage03_items_and_atomics': (),
    'stage03_local_types': (),
    'stage03_lowered_expression_index': (),
    'stage03_package_escapes': (),
    'stage03_package_fields': (),
    'stage03_package_openings': (),
    'stage03_patterns': (),
    'stage03_selections': (),
    'stage03_type_reference_lowering': (),
    'stage03_typing_queries': (),
    'stage03_undeclared_type_names': (),
    'stage04_applied_conformances': (),
    'stage04_applied_implementation_args': (),
    'stage04_call_sites': (),
    'stage04_callable_binder': (),
    'stage04_defaults_interrupts_and_math': (),
    'stage04_domain_applications': (),
    'stage04_finite_families_core': (),
    'stage04_finite_families': (),
    'stage04_mathematical_definitions': (),
    'stage04_preparation_passes': (),
    'stage04_provider_methods': (),
    'stage04_quotients_and_integer_families': (),
    'stage04_reflection_targets': (),
    'stage04_requirement_applications': (),
    'stage04_specialization_applications': (),
    'stage04_specialization_index': (),
    'stage04_template_copy_validation': (),
    'stage04_type_expression_sites': (),
    'prepared_typed_trees_to_lowered_program': ('stage05_access_views', 'stage05_array_storage', 'stage05_assembly_and_rejections', 'stage05_lowering_body', 'stage05_body_and_signatures', 'stage05_body_expressions', 'stage05_byte_observations_and_fixed_bytes', 'stage05_bytes_comparisons_and_identity_type', 'stage05_call_callback_bindings_and_clause_calls', 'stage05_call_primitives', 'stage05_call_rigid_and_signatures', 'stage05_call_statements_and_selection', 'stage05_callables', 'stage05_callables_and_abis', 'stage05_calling_and_operators', 'stage05_canonical_packages_and_views', 'stage05_clause_operands_and_logical_inputs', 'stage05_clause_terms_helpers_and_applied', 'stage05_clauses_stratum_and_content', 'stage05_compilation', 'stage05_lowering_components', 'stage05_components_rankings_and_finish', 'stage05_content_projections', 'stage05_contract_reading', 'stage05_lowering_core', 'stage05_declare', 'stage05_domain_predicates_and_numeric_contracts', 'stage05_elaboration', 'stage05_expression_binary_and_erased', 'stage05_family_proofs', 'stage05_float_and_reflection', 'stage05_frame_types_and_join_reads', 'stage05_inhabitation_places_and_observations', 'stage05_interrupts_quotients_and_math_callees', 'stage05_logical_clauses_and_declarations', 'stage05_lower_boundaries_and_suspension', 'stage05_lower_calls_and_places', 'stage05_lower_conditions_content_joins', 'stage05_lowering_control', 'stage05_lower_machine_order_and_ranking', 'stage05_machine_conformers', 'stage05_machine_contracts', 'stage05_machine_rows_and_witnesses', 'stage05_machine_shape_and_components', 'stage05_machine_signatures', 'stage05_mathematics_and_predicates', 'stage05_place_overlap_and_waves', 'stage05_projections_and_identity', 'stage05_publication', 'stage05_qualifications', 'stage05_rankings_and_theorems', 'stage05_references', 'stage05_requirement_applications_and_policy', 'stage05_resident_and_activation_primitives', 'stage05_result_lifetimes_and_views', 'stage05_selection_questions', 'stage05_signature_data_definitions', 'stage05_signature_expressions_and_place_records', 'stage05_signature_families_and_functions', 'stage05_signature_fuel_and_lifted', 'stage05_source_layouts', 'stage05_source_record_realization', 'stage05_source_records', 'stage05_statements_and_transitions', 'stage05_storage_patterns_and_record_params', 'stage05_storage_places_members_and_indices', 'stage05_storage_shapes_and_witness_stubs', 'stage05_storage_views_and_paths', 'stage05_sum_disposal_and_selections', 'stage05_supply_authority_and_boundaries', 'stage05_supply_packages_and_providers', 'stage05_supply_services', 'stage05_supply_subjects_and_families', 'stage05_typing_carriers', 'stage05_typing_conversions', 'stage05_typing_domains', 'stage05_typing_families', 'stage05_typing_generics', 'stage05_typing_laws', 'stage05_typing_quotients', 'stage05_typing_types', 'stage05_typing_values_and_order',),
    'stage05_access_views': (),
    'stage05_array_storage': (),
    'stage05_assembly_and_rejections': (),
    'stage05_lowering_body': (),
    'stage05_body_and_signatures': (),
    'stage05_body_expressions': (),
    'stage05_byte_observations_and_fixed_bytes': (),
    'stage05_bytes_comparisons_and_identity_type': (),
    'stage05_call_callback_bindings_and_clause_calls': (),
    'stage05_call_primitives': (),
    'stage05_call_rigid_and_signatures': (),
    'stage05_call_statements_and_selection': (),
    'stage05_callables': (),
    'stage05_callables_and_abis': (),
    'stage05_calling_and_operators': (),
    'stage05_canonical_packages_and_views': (),
    'stage05_clause_operands_and_logical_inputs': (),
    'stage05_clause_terms_helpers_and_applied': (),
    'stage05_clauses_stratum_and_content': (),
    'stage05_compilation': (),
    'stage05_lowering_components': (),
    'stage05_components_rankings_and_finish': (),
    'stage05_content_projections': (),
    'stage05_contract_reading': (),
    'stage05_lowering_core': (),
    'stage05_declare': (),
    'stage05_domain_predicates_and_numeric_contracts': (),
    'stage05_elaboration': (),
    'stage05_expression_binary_and_erased': (),
    'stage05_family_proofs': (),
    'stage05_float_and_reflection': (),
    'stage05_frame_types_and_join_reads': (),
    'stage05_inhabitation_places_and_observations': (),
    'stage05_interrupts_quotients_and_math_callees': (),
    'stage05_logical_clauses_and_declarations': (),
    'stage05_lower_boundaries_and_suspension': (),
    'stage05_lower_calls_and_places': (),
    'stage05_lower_conditions_content_joins': (),
    'stage05_lowering_control': (),
    'stage05_lower_machine_order_and_ranking': (),
    'stage05_machine_conformers': (),
    'stage05_machine_contracts': (),
    'stage05_machine_rows_and_witnesses': (),
    'stage05_machine_shape_and_components': (),
    'stage05_machine_signatures': (),
    'stage05_mathematics_and_predicates': (),
    'stage05_place_overlap_and_waves': (),
    'stage05_projections_and_identity': (),
    'stage05_publication': (),
    'stage05_qualifications': (),
    'stage05_rankings_and_theorems': (),
    'stage05_references': (),
    'stage05_requirement_applications_and_policy': (),
    'stage05_resident_and_activation_primitives': (),
    'stage05_result_lifetimes_and_views': (),
    'stage05_selection_questions': (),
    'stage05_signature_data_definitions': (),
    'stage05_signature_expressions_and_place_records': (),
    'stage05_signature_families_and_functions': (),
    'stage05_signature_fuel_and_lifted': (),
    'stage05_source_layouts': (),
    'stage05_source_record_realization': (),
    'stage05_source_records': (),
    'stage05_statements_and_transitions': (),
    'stage05_storage_patterns_and_record_params': (),
    'stage05_storage_places_members_and_indices': (),
    'stage05_storage_shapes_and_witness_stubs': (),
    'stage05_storage_views_and_paths': (),
    'stage05_sum_disposal_and_selections': (),
    'stage05_supply_authority_and_boundaries': (),
    'stage05_supply_packages_and_providers': (),
    'stage05_supply_services': (),
    'stage05_supply_subjects_and_families': (),
    'stage05_typing_carriers': (),
    'stage05_typing_conversions': (),
    'stage05_typing_domains': (),
    'stage05_typing_families': (),
    'stage05_typing_generics': (),
    'stage05_typing_laws': (),
    'stage05_typing_quotients': (),
    'stage05_typing_values_and_order': (),
    'lowered_program_to_checked_program': (
        'stage06_arrivals_and_captured_contracts', 'stage06_calls_and_storage_check',
        'stage06_control_flow_check', 'stage06_joins_scope', 'stage06_discharge_knowledge_index',
        'stage06_effects', 'stage06_effects_check', 'stage06_formation',
        'stage06_obligation_checks', 'stage06_obligations', 'stage06_proof_reuse_and_oracle',
        'stage06_proof_arithmetic', 'stage06_proof_counterexample', 'stage06_proof_equality',
        'stage06_proof_floats', 'stage06_proof_known', 'stage06_proof_laws',
        'stage06_proof_ordering', 'stage06_proof_search', 'stage06_publication',
        'stage06_reports', 'stage06_storage', 'stage06_storage_places',
        'stage06_storage_backing', 'stage06_storage_bindings', 'stage06_storage_establishment',
        'stage06_storage_lifecycle', 'stage06_storage_loans', 'stage06_storage_log',
        'stage06_storage_omission', 'stage06_storage_reaching', 'stage06_storage_reads',
        'stage06_storage_structure', 'stage06_storage_views', 'stage06_verdict',
        'stage06_verdict_checks', 'stage06_verdict_publication',),
    'stage06_arrivals_and_captured_contracts': (),
    'stage06_calls_and_storage_check': (),
    'stage06_control_flow_check': (),
    'stage06_joins_scope': (),
    'stage06_discharge_knowledge_index': (),
    'stage06_effects': (),
    'stage06_effects_check': (),
    'stage06_formation': (),
    'stage06_obligation_checks': (),
    'stage06_obligations': (),
    'stage06_proof_reuse_and_oracle': (),
    'stage06_proof_counterexample': (),
    'stage06_proof_equality': (),
    'stage06_proof_floats': (),
    'stage06_proof_known': (),
    'stage06_proof_laws': (),
    'stage06_proof_ordering': (),
    'stage06_proof_search': (),
    'stage06_publication': (),
    'stage06_reports': (),
    'stage06_storage': (),
    'stage06_storage_places': (),
    'stage06_storage_backing': ('compiler_foundation',),
    'stage06_storage_bindings': (),
    'stage06_storage_establishment': (),
    'stage06_storage_lifecycle': (),
    'stage06_storage_loans': (),
    'stage06_storage_log': (),
    'stage06_storage_omission': (),
    'stage06_storage_reaching': (),
    'stage06_storage_reads': (),
    'stage06_storage_structure': (),
    'stage06_storage_views': ('compiler_foundation',),
    'stage06_verdict': (),
    'stage06_verdict_checks': (),
    'stage06_verdict_publication': (),
    'checked_program_to_psi': (
        'stage07_accepted_production', 'stage07_build_bindings', 'stage07_build_companions',
        'stage07_build_custody', 'stage07_package_callables', 'stage07_package_review',
        'stage07_production_and_build', 'stage07_provider_supply',
        'stage07_publication_build_companions', 'stage07_publication_package_review',
        'stage07_publication_provider_supply', 'stage07_publication_selection_questions',
        'stage07_selection_publication', 'stage07_selection_declarations',
        'stage07_selection_questions', 'stage07_source', 'stage07_source_selections',),
    'stage07_accepted_production': (),
    'stage07_build_bindings': (),
    'stage07_build_companions': (),
    'stage07_build_custody': (),
    'stage07_package_callables': (),
    'stage07_package_review': (),
    'stage07_production_and_build': (),
    'stage07_provider_supply': (),
    'stage07_publication_build_companions': (),
    'stage07_publication_package_review': (),
    'stage07_publication_provider_supply': (),
    'stage07_publication_selection_questions': (),
    'stage07_selection_publication': (),
    'stage07_selection_declarations': (),
    'stage07_selection_questions': (),
    'stage07_source': (),
    'stage07_source_selections': (),
    'psi_to_native_verification': ('backend_behavior_exclusions', 'component_description', 'component_description_retained_plan', 'bound_installations', 'installation_admission', 'installation_conditions', 'installation_admission_selected_control_and_spills', 'installation_admission_selected_expressions', 'psi_to_native_isa_conformance', 'native_binding_admission', 'backend_numeric_intrinsics', 'provider_admission_access_lifecycles', 'terminal_authority_receipts', 'provider_admission_authority_review', 'provider_admission_review_context', 'native_provider_admission', 'provider_admission_call_validation', 'provider_admission_callback_entries', 'provider_cohorts', 'provider_admission_external_mechanisms', 'provider_admission_fixed_activations', 'provider_admission_host_import_policies', 'provider_admission_installed_interrupt_helpers', 'provider_admission_isolated_execution', 'provider_admission_policy_catalog', 'provider_admission_installation_and_bindings', 'provider_stack_contribution', 'provider_admission_settlement_and_installation', 'provider_admission_source_evaluated_bindings', 'provider_admission_source_imports', 'provider_admission_static_interrupts', 'provider_admission_task_activations', 'provider_admission_terminal_authority_policy', 'provider_correspondence', 'backend_direct_boundaries', 'published_object_verification', 'runtime_publication', 'psi_to_native_stage_validators', 'backend_target_providers',),
    'psi_program_identity': ('wire',),
    'native_intrinsics': ('compiler_foundation', 'wire',),
    'backend_behavior_exclusions': ('compiler_foundation', 'wire',),
    'component_description': ('wire',),
    'component_description_retained_plan': (),
    'bound_installations': ('wire',),
    'installation_admission': ('compiler_foundation', 'wire',),
    'installation_conditions': ('backend_target', 'omega_record_storage', 'psi_program_identity', 'wire',),
    'installation_admission_selected_control_and_spills': (),
    'installation_admission_selected_expressions': (),
    'psi_to_native_isa_conformance': (),
    'native_binding_admission': ('wire',),
    'backend_numeric_intrinsics': ('compiler_foundation',),
    'provider_admission_access_lifecycles': (),
    'terminal_authority_receipts': ('backend_target', 'compiler_foundation', 'native_intrinsics', 'wire',),
    'provider_admission_authority_review': (),
    'provider_admission_review_context': (),
    'native_provider_admission': (),
    'provider_admission_call_validation': (),
    'provider_admission_callback_entries': (),
    'provider_cohorts': ('compiler_foundation', 'wire',),
    'provider_admission_external_mechanisms': (),
    'provider_admission_fixed_activations': (),
    'provider_admission_host_import_policies': (),
    'provider_admission_installed_interrupt_helpers': (),
    'provider_admission_isolated_execution': (),
    'provider_admission_policy_catalog': (),
    'provider_admission_installation_and_bindings': (),
    'provider_stack_contribution': ('wire',),
    'provider_admission_settlement_and_installation': (),
    'provider_admission_source_evaluated_bindings': (),
    'provider_admission_source_imports': (),
    'provider_admission_static_interrupts': (),
    'provider_admission_task_activations': (),
    'provider_admission_terminal_authority_policy': (),
    'provider_correspondence': ('compiler_foundation',),
    'backend_direct_boundaries': ('compiler_foundation', 'wire',),
    'published_object_verification': (),
    'runtime_publication': ('wire',),
    'psi_to_native_stage_validators': (),
    'backend_target_providers': ('compiler_foundation', 'wire',),
    'compiler_psi_to_native': ('allocate_ipra', 'psi_to_native_verification', 'backend_calling_conventions', 'backend_image_emission',
        'backend_isa_aarch64', 'backend_isa_x86_64', 'backend_native_artifact', 'backend_target',
        'backend_target_aarch64', 'backend_target_x86_64', 'backend_wasm', 'compiler_foundation', 'compiler_psi',
        'encoding_admission_jump_threading', 'encoding_and_layout', 'frame_admission', 'image_macho', 'image_pe',
        'native_driver_callback_thunks', 'native_driver_compile_body_and_observations',
        'native_driver_component_settlement', 'native_driver_component_suppliers',
        'native_driver_dispatch_and_runtime', 'native_driver_handler_order', 'native_driver_image_and_callables',
        'native_driver_inputs_and_suppliers', 'native_driver_installation_inputs',
        'native_driver_psi_to_native_facade', 'native_encoding_admission', 'native_image_elf',
        'selected_aegraph_dp_extract', 'selected_instruction_operations',
        'selected_instructions_to_bound_framed_machine',
        'selected_instructions_to_selected_instructions',
        'admitted_native_inputs_to_abstract_operations', 'backend_instruction_selection',
        'backend_target_lowering', 'selected_slp_vectorize', 'wire',),
    'omega_interpreter': ('compiler_foundation', 'compiler_psi', 'interpreter_atomics_and_call_args',
        'interpreter_byte_sequences', 'interpreter_host_imports', 'interpreter_host_numerics',
        'interpreter_memory_extents', 'interpreter_numeric_imports', 'interpreter_storage_access', 'wire',),
    'omega_package_manager': ('package_manager_local_capture_policy_and_identity',
        'package_manager_lockfile_primitives', 'package_manager_review_build_session',
        'package_manager_review_compare', 'package_manager_review_inspect',
        'package_manager_transaction_review_and_state', 'package_review_decision', 'pm_dependency_declarations_edit',
        'pm_dependency_graph_reconcile', 'pm_project_services_and_command_state',
        'pm_publication_transaction', 'pm_reviewed_host_packages', 'source_acquisition_selection', 'wire',),
    'omega_source': ('omega_source_text', 'source_lexer_literals', 'wire',),
    'backend_calling_conventions': ('backend_target', 'compiler_foundation', 'compiler_psi', 'wire',),
    'backend_image_emission': ('image_emission_body_footprint', 'image_emission_boundary_result_and_bytes',
        'image_emission_completion_receipts', 'image_emission_component_object_and_shared',
        'image_emission_dynamic_elf', 'image_emission_entry_effects',
        'image_emission_function_fragment_production', 'image_emission_hosted_boundary_settlements',
        'image_emission_hosted_entry_storage', 'image_emission_hosted_program',
        'image_emission_hosted_receiver_custody', 'image_emission_hosted_receiver_instructions',
        'image_emission_hosted_unit_entry', 'image_emission_hosted_unit_stacks',
        'image_emission_installed_stack', 'image_emission_internal_calls',
        'image_emission_layout_selections', 'image_emission_object_carriers_and_faults',
        'image_emission_physical_entry', 'image_emission_port_effects',
        'image_emission_private_entry_origin', 'image_emission_private_object_composition',
        'image_emission_published_entry_bytes', 'image_emission_runtime_scalar_custody',
        'image_emission_stack_and_custody', 'image_emission_stack_demand',
        'image_emission_structural_validation',),
    'backend_isa_aarch64': ('backend_calling_conventions', 'backend_target', 'backend_target_aarch64',
        'compiler_foundation', 'compiler_psi', 'selected_instruction_operations', 'wire',),
    'backend_isa_x86_64': ('backend_calling_conventions', 'backend_target', 'backend_target_x86_64',
        'compiler_foundation', 'compiler_psi', 'wire',),
    'backend_native_artifact': ('native_artifact_abi_and_artifact_validation',
        'native_artifact_emission_and_identity', 'native_artifact_foreign_calls',
        'native_artifact_internal_and_fragment_custody', 'native_artifact_operator_applications',
        'native_artifact_physical_hashing_and_projection', 'native_artifact_provider_custody',
        'native_artifact_provider_replay_and_scope', 'native_artifact_provisions_and_fragments', 'wire',),
    'backend_register_model': ('backend_target', 'wire',),
    'backend_target': ('compiler_foundation', 'wire',),
    'backend_target_aarch64': ('backend_calling_conventions', 'backend_register_model', 'backend_target',
        'compiler_foundation', 'compiler_psi', 'wire',),
    'backend_target_x86_64': ('backend_calling_conventions', 'backend_register_model', 'backend_target',
        'compiler_foundation', 'compiler_psi', 'wire',),
    'backend_wasm': ('backend_wasm_emit_and_component_wrap', 'backend_wasm_lower_function_and_coroutine',),
    'backend_wasm_emit_and_component_wrap': (),
    'backend_wasm_lower_function_and_coroutine': (),
    'body_encoding': (),
    'build_input_trees': ('wire',),
    'build_planning': ('backend_target',),
    'compiler_build_inputs_anonymous_owner': ('build_input_trees', 'wire',),
    'encoding_and_layout': ('backend_target', 'body_encoding', 'encoding_and_layout_body_object_pools',
        'encoding_and_layout_code_and_entry_layout', 'encoding_and_layout_entry_encoders',
        'encoding_and_layout_fixed_activations', 'encoding_and_layout_import_and_internet_entries',
        'encoding_and_layout_text_section_and_imports', 'encoding_and_layout_x86_peephole',
        'exit_contract', 'fixed_activation_entries', 'fragment_emission', 'frame_application',
        'native_encoding_admission', 'ordinary_layout_and_fallthrough', 'pgo_layout',
        'resolve_layout_and_views', 'text_placement_validation', 'wire',),
    'encoding_and_layout_body_object_pools': (),
    'encoding_and_layout_code_and_entry_layout': (),
    'encoding_and_layout_entry_encoders': (),
    'encoding_and_layout_fixed_activations': (),
    'encoding_and_layout_import_and_internet_entries': (),
    'encoding_and_layout_text_section_and_imports': (),
    'encoding_and_layout_x86_peephole': (),
    'exit_contract': (),
    'fixed_activation_entries': (),
    'fragment_emission': (),
    'frame_application': (),
    'image_emission_body_footprint': (),
    'image_emission_boundary_result_and_bytes': (),
    'image_emission_completion_receipts': (),
    'image_emission_component_object_and_shared': (),
    'image_emission_dynamic_elf': (),
    'image_emission_entry_effects': (),
    'image_emission_function_fragment_production': (),
    'image_emission_hosted_boundary_settlements': (),
    'image_emission_hosted_entry_storage': (),
    'image_emission_hosted_program': (),
    'image_emission_hosted_receiver_custody': (),
    'image_emission_hosted_receiver_instructions': (),
    'image_emission_hosted_unit_entry': (),
    'image_emission_hosted_unit_stacks': (),
    'image_emission_installed_stack': (),
    'image_emission_internal_calls': (),
    'image_emission_layout_selections': (),
    'image_emission_object_carriers_and_faults': (),
    'image_emission_physical_entry': (),
    'image_emission_port_effects': (),
    'image_emission_private_entry_origin': (),
    'image_emission_private_object_composition': (),
    'image_emission_published_entry_bytes': (),
    'image_emission_runtime_scalar_custody': (),
    'image_emission_stack_and_custody': (),
    'image_emission_stack_demand': (),
    'image_emission_structural_validation': (),
    'image_macho': ('backend_target', 'wire',),
    'image_pe': ('backend_target', 'wire',),
    'interpreter_atomics_and_call_args': (),
    'interpreter_byte_sequences': (),
    'interpreter_host_imports': (),
    'interpreter_host_numerics': (),
    'interpreter_memory_extents': (),
    'interpreter_numeric_imports': ('compiler_foundation',),
    'interpreter_storage_access': (),
    'native_artifact_abi_and_artifact_validation': (),
    'native_artifact_emission_and_identity': (),
    'native_artifact_foreign_calls': (),
    'native_artifact_internal_and_fragment_custody': (),
    'native_artifact_operator_applications': (),
    'native_artifact_physical_hashing_and_projection': (),
    'native_artifact_provider_custody': (),
    'native_artifact_provider_replay_and_scope': (),
    'native_artifact_provisions_and_fragments': (),
    'native_driver_callback_thunks': (),
    'native_driver_compile_body_and_observations': (),
    'native_driver_component_settlement': (),
    'native_driver_component_suppliers': (),
    'native_driver_dispatch_and_runtime': (),
    'native_driver_handler_order': (),
    'native_driver_image_and_callables': (),
    'native_driver_inputs_and_suppliers': (),
    'native_driver_installation_inputs': (),
    'native_driver_psi_to_native_facade': (),
    'native_encoding_admission': ('backend_target', 'wire',),
    'native_image': ('backend_target', 'wire',),
    'native_image_elf': ('backend_target', 'native_image', 'wire',),
    'omega_record_storage': ('omega_source_text', 'wire',),
    'ordinary_layout_and_fallthrough': (),
    'package_manager_lockfile_primitives': (),
    'package_manager_review_build_session': (),
    'package_manager_review_compare': ('wire',),
    'package_manager_review_inspect': (),
    'package_manager_source_acquisition_local': (),
    'package_manager_transaction_review_and_state': (),
    'package_review_decision': (),
    'pgo_layout': (),
    'pm_bundled_build_store': ('build_inputs_declarations_and_library',
        'package_manager_source_acquisition_local', 'wire',),
    'pm_dependency_declarations_edit': ('wire',),
    'pm_dependency_graph_reconcile': (),
    'pm_project_services_and_command_state': (),
    'pm_publication_transaction': (),
    'pm_reviewed_host_packages': (),
    'psi_application_identity': ('wire',),
    'psi_artifact_codec': ('omega_record_storage', 'omega_source_text', 'psi_application_identity',
        'psi_artifact_wire', 'psi_callable_encoding', 'psi_declaration_encoding',
        'psi_effect_contracts', 'psi_publication_records', 'wire',),
    'psi_artifact_wire': ('control_graph', 'psi_callable_encoding', 'psi_declaration_encoding',
        'psi_optimization_selections', 'wire',),
    'psi_callable_encoding': ('wire',),
    'psi_declaration_encoding': ('wire',),
    'psi_effect_contracts': ('wire',),
    'psi_optimization_selections': ('wire',),
    'psi_publication_records': ('omega_record_storage', 'omega_source_text', 'wire',),
    'resolve_layout_and_views': (),
    'selected_instructions_to_bound_framed_machine': ('allocate_ipra', 'cold_call_split',
        'fixed_view_copy_recovery', 'home_assignment', 'native03_call_plans',
        'native03_fixed_occurrences', 'native03_origins_and_returns', 'native_entry_planning',
        'native_stage03_frame_layout', 'native_stage03_frame_protocol', 'post_allocation_manifest',
        'post_allocation_opt', 'preservation_compute', 'runtime_spill_recovery',
        'runtime_spill_selection', 'runtime_spill_slots', 'runtime_spill_spans', 'runtime_spill_uses',
        'stage03_pressure_rematerialization', 'stage03_runtime_rematerialization',
        'stage03_runtime_split',),
    'cold_call_split': (),
    'fixed_view_copy_recovery': (),
    'home_assignment': (),
    'native03_call_plans': (),
    'native03_fixed_occurrences': (),
    'native03_origins_and_returns': (),
    'native_entry_planning': ('backend_target', 'wire',),
    'native_stage03_frame_layout': (),
    'native_stage03_frame_protocol': (),
    'post_allocation_manifest': (),
    'post_allocation_opt': (),
    'preservation_compute': (),
    'runtime_spill_recovery': ('wire',),
    'runtime_spill_selection': (),
    'runtime_spill_slots': (),
    'runtime_spill_spans': (),
    'runtime_spill_uses': (),
    'stage03_pressure_rematerialization': (),
    'stage03_runtime_rematerialization': (),
    'stage03_runtime_split': (),
    'selected_instructions_to_selected_instructions': ('address_mode_fold', 'block_promotion', 'block_state',
        'call_inlining', 'cleanup', 'cleanup_passes', 'dead_compare_admission',
        'encoded_scalar_specialization', 'external_coalescing', 'flag_ccmp_addr_cse', 'if_convert',
        'licm', 'licm_and_slot_analysis', 'load_forwarding_and_dead_compare', 'packed_inst_promotion',
        'pair_memory_and_cleanup', 'pressure_order', 'scalar_float_promotion', 'scalar_immediates',
        'selected_address_cse', 'selected_address_fold_and_state', 'selected_aegraph_bridge',
        'selected_aegraph_dp_extract', 'selected_aegraph_egraph', 'selected_aegraph_rewrites',
        'selected_ccmp', 'selected_constant_condition_rewrites', 'selected_copy_and_extension_rewrites',
        'selected_flag_reuse', 'selected_literal_fold_rewrites', 'selected_pair_memory',
        'selected_strength_reduce', 'selected_structural_and_progress', 'slot_analysis',
        'strength_reduce_and_cleanup', 'vec256_promotion', 'vector_promotion',),
    'address_mode_fold': (),
    'block_promotion': (),
    'block_state': (),
    'call_inlining': (),
    'cleanup': (),
    'cleanup_passes': (),
    'dead_compare_admission': (),
    'encoded_scalar_specialization': (),
    'external_coalescing': (),
    'flag_ccmp_addr_cse': (),
    'if_convert': (),
    'licm': (),
    'licm_and_slot_analysis': (),
    'load_forwarding_and_dead_compare': ('wire',),
    'packed_inst_promotion': (),
    'pair_memory_and_cleanup': (),
    'pressure_order': (),
    'scalar_float_promotion': (),
    'scalar_immediates': ('backend_target', 'wire',),
    'selected_address_cse': (),
    'selected_address_fold_and_state': (),
    'selected_aegraph_bridge': (),
    'selected_aegraph_egraph': (),
    'selected_aegraph_rewrites': (),
    'selected_ccmp': (),
    'selected_constant_condition_rewrites': (),
    'selected_copy_and_extension_rewrites': (),
    'selected_flag_reuse': (),
    'selected_literal_fold_rewrites': (),
    'selected_pair_memory': (),
    'selected_strength_reduce': (),
    'selected_structural_and_progress': (),
    'slot_analysis': (),
    'strength_reduce_and_cleanup': (),
    'vec256_promotion': (),
    'vector_promotion': (),
    'admitted_native_inputs_to_abstract_operations': ('admit_abstract_lowering',
        'admit_callback_storage_and_signatures', 'admit_calling_policy_plans',
        'admit_calling_policy_selection', 'admit_folded_entry_and_settlements',
        'admit_machine_and_scalar_lowering', 'admit_native_execution_and_exports',
        'admit_program_entry', 'admit_provider_rows_and_review',
        'admit_scalar_completion_and_custody', 'admit_selected_input_and_loop_lengths',
        'admit_storage_lowering', 'admit_target_supply', 'native_execution_scope',),
    'admit_abstract_lowering': (),
    'admit_callback_storage_and_signatures': (),
    'admit_calling_policy_plans': (),
    'admit_calling_policy_selection': (),
    'admit_folded_entry_and_settlements': (),
    'admit_machine_and_scalar_lowering': (),
    'admit_native_execution_and_exports': (),
    'admit_program_entry': (),
    'admit_provider_rows_and_review': (),
    'admit_scalar_completion_and_custody': (),
    'admit_selected_input_and_loop_lengths': (),
    'admit_storage_lowering': (),
    'admit_target_supply': (),
    'native_execution_reach': (),
    'native_execution_scope': ('backend_target', 'native_execution_reach',),
    'backend_target_lowering': ('backend_target_lowering_dense_id_tables',
        'backend_target_lowering_function_signature_and_abi',
        'backend_target_lowering_preparation', 'backend_target_lowering_structural_layout',
        'target_lowering_boundary_custody_and_writes', 'target_lowering_control_flow_and_calls',
        'target_lowering_floats_scalars_and_interrupts', 'target_lowering_observations_and_references',
        'target_lowering_origins_interrupts_and_borrows', 'target_lowering_unit_stores_and_case',),
    'backend_target_lowering_dense_id_tables': (),
    'backend_target_lowering_function_signature_and_abi': (),
    'backend_target_lowering_preparation': (),
    'backend_target_lowering_structural_layout': (),
    'target_lowering_boundary_custody_and_writes': (),
    'target_lowering_control_flow_and_calls': (),
    'target_lowering_floats_scalars_and_interrupts': (),
    'target_lowering_observations_and_references': (),
    'target_lowering_origins_interrupts_and_borrows': (),
    'target_lowering_unit_stores_and_case': (),
    'selected_slp_vectorize': (),
    'backend_instruction_selection': ('aggregate_array_and_zeroed_inputs',
        'arithmetic_policies_and_shifts', 'auto_vectorize', 'boolean_branch_fusion',
        'boolean_value_and_conversion', 'byte_concat_and_owner_inputs',
        'bytes_view_homes_and_extent', 'call_abi_input_site_and_owned',
        'call_marshaling_and_dispatch', 'control_flow_and_terminators',
        'edge_transfer_addresses_and_refs', 'edge_transfer_construction',
        'edge_transfer_descriptors', 'float_constant_hoist', 'forward_fixed_views',
        'ieee_float_arithmetic', 'interrupt_installation_guards', 'jump_contraction',
        'local_slot_forwarding', 'memory_atomics_and_accessors',
        'packed_simd_and_crypto_lowering', 'place_aliasing',
        'primitive_local_and_case_edge_transfers', 'reference_and_record_inputs',
        'scalar_array_and_value_transport', 'scoped_ranges',
        'scoped_ranges_relations_and_queries', 'selection_constraints_and_inputs',
        'shared_parameters', 'shifted_alu_fusion', 'slp_vectorize',
        'static_interrupts_and_foreign_abi', 'storage_aliasing_and_leaf_copy',
        'storage_and_arrival_inputs', 'structural_records_arrays_and_runs',
        'structural_references_and_descriptors', 'structural_scalars_and_bitfields',
        'structural_storage_and_activation', 'structural_subslice_and_concat',
        'structural_views_literals_and_writes', 'structural_zero_fill_and_tags',
        'transport_backings_and_params', 'transport_forwarding_and_contraction',
        'view_descriptor_loads', 'wide_integer_arithmetic_and_shifts',
        'wide_integer_storage_and_abi',),
    'aggregate_array_and_zeroed_inputs': (),
    'arithmetic_policies_and_shifts': (),
    'auto_vectorize': (),
    'boolean_branch_fusion': (),
    'boolean_value_and_conversion': (),
    'byte_concat_and_owner_inputs': (),
    'bytes_view_homes_and_extent': (),
    'call_abi_input_site_and_owned': (),
    'call_marshaling_and_dispatch': (),
    'control_flow_and_terminators': (),
    'edge_transfer_addresses_and_refs': (),
    'edge_transfer_construction': (),
    'edge_transfer_descriptors': (),
    'float_constant_hoist': (),
    'forward_fixed_views': (),
    'ieee_float_arithmetic': (),
    'interrupt_installation_guards': (),
    'jump_contraction': (),
    'local_slot_forwarding': (),
    'memory_atomics_and_accessors': (),
    'packed_simd_and_crypto_lowering': (),
    'place_aliasing': (),
    'primitive_local_and_case_edge_transfers': (),
    'reference_and_record_inputs': (),
    'scalar_array_and_value_transport': (),
    'scoped_ranges': (),
    'scoped_ranges_relations_and_queries': (),
    'selection_constraints_and_inputs': (),
    'shared_parameters': (),
    'shifted_alu_fusion': (),
    'slp_vectorize': (),
    'static_interrupts_and_foreign_abi': (),
    'storage_aliasing_and_leaf_copy': (),
    'storage_and_arrival_inputs': (),
    'structural_records_arrays_and_runs': (),
    'structural_references_and_descriptors': (),
    'structural_scalars_and_bitfields': (),
    'structural_storage_and_activation': (),
    'structural_subslice_and_concat': (),
    'structural_views_literals_and_writes': (),
    'structural_zero_fill_and_tags': (),
    'transport_backings_and_params': (),
    'transport_forwarding_and_contraction': (),
    'view_descriptor_loads': (),
    'wide_integer_arithmetic_and_shifts': (),
    'wide_integer_storage_and_abi': (),
    'source_admission': ('compiler_foundation', 'omega_source_text', 'wire',),
    'source_parser_expressions': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'syntax_trees_text',),
    'source_parser_token_input': ('compiler_foundation', 'psi_tokens', 'syntax_trees_text',),
    'stage01_data_and_domain_declarations': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'syntax_trees_text',),
    'syntax_trees_text': ('compiler_foundation',),
    'stage01_declarations': ('psi_tokens',),
    'stage01_domain_propositions_and_namespaces': ('psi_tokens', 'source_parser_token_input', 'syntax_trees_text',),
    'stage01_file_qualifiers': ('syntax_trees_text',),
    'stage01_machines_and_math_bindings': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'stage01_contracts', 'stage01_operators_and_postfix', 'stage01_parameters_and_properties', 'stage01_statements_and_transitions', 'syntax_trees_text',),
    'stage01_operators_and_postfix': ('compiler_foundation', 'psi_tokens', 'syntax_trees_text',),
    'stage01_parameters_and_properties': ('compiler_foundation', 'psi_tokens', 'source_parser_token_input', 'stage01_types_and_cast_entries', 'syntax_trees_text',),
    'stage01_pattern_bindings': ('compiler_foundation', 'psi_tokens', 'syntax_trees_text',),
    'stage01_pattern_rows': ('psi_tokens', 'source_parser_expressions', 'source_parser_token_input', 'stage01_pattern_bindings', 'stage01_patterns_and_membership', 'syntax_trees_text',),
    'stage01_patterns_and_membership': ('psi_tokens',),
    'stage01_statements_and_transitions': ('psi_tokens', 'source_parser_expressions', 'source_parser_token_input', 'stage01_contracts', 'stage01_pattern_rows', 'syntax_trees_text',),
    'stage01_types_and_cast_entries': ('compiler_foundation', 'psi_tokens', 'source_parser_expressions', 'source_parser_token_input', 'syntax_trees_text',),
    'stage04_const_value_substitution': (),
    'stage05_typing_types': (),
    'text_placement_validation': (),
    'typed_trees_const_eval_and_canonical': (),
}
CONSTRUCTION_PACKAGES = (
    ('omega_construction', 'source/application/construction', 0),
    ('wire', 'source/foundation/wire', 0),
    ('system', 'source/library/system', 2),
    ('omega_language_core', 'source/library/core', 1),
)
CONSTRUCTION_DEPENDENCIES = 'tests/bootstrap/independent/construction.dependencies'


def construction_aliases(snapshot, revision):
    # Read the explicit adapter inputs from the same revision as the sources.
    # Deployments before this list existed registered wire and system.
    contents = deployment_origins.snapshot_file(snapshot, revision, CONSTRUCTION_DEPENDENCIES)
    if contents is None:
        return ('wire', 'system')
    aliases = tuple(contents.decode('ascii').splitlines())
    allowed = {name for name, _, _ in CONSTRUCTION_PACKAGES[1:-1]}
    if len(set(aliases)) != len(aliases) or not set(aliases) <= allowed:
        raise ValueError('unknown or duplicate construction dependency')
    return aliases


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


def package_graph(product_cli, *, snapshot=ROOT, revision=None):
    if product_cli:
        packages, dependencies = hosted_graph(snapshot, revision)
    else:
        aliases = construction_aliases(snapshot, revision)
        packages = [row for row in CONSTRUCTION_PACKAGES
                    if row[0] in ('omega_construction', 'omega_language_core', *aliases)]
        dependencies = {'omega_construction': aliases}
    ordinals = {name: i for i, (name, _, _) in enumerate(packages)}
    edges = [(ordinals[owner], ordinals[alias], alias)
             for owner, aliases in dependencies.items() for alias in aliases]
    return packages, edges


ENTRY_NAME = b'entry_start'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate_build_sources(packages, sources, entries):
    if len(sources) > 1024 or len(entries) != len(packages):
        raise ValueError('expected one Build entry selection per package and at most 1024 Build units')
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
    if len(package_rows) > 1024 or len(edge_rows) > 2048 or len(unit_rows) + len(build_rows) > 8192:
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


def compiler_input(with_build_sources=False, *, product_cli=False, revision=None, snapshot=ROOT):
    if revision is not None:
        deployment_origins.check_revision(snapshot, revision)
    package_specs, dependency_edges = package_graph(product_cli, snapshot=snapshot, revision=revision)
    imports = deployment_origins.hosted_imports(snapshot, revision) if product_cli else {}
    if not imports.keys() <= {root.encode('ascii') for _, root, _ in package_specs}:
        raise ValueError('explicit hosted import belongs to an absent package')
    entry = package_specs[0][1] + '/main.omg'
    sources = []
    declarations = []
    build_sources = []
    for package, (_, directory, role) in enumerate(package_specs):
        root = PurePosixPath(directory)
        extra = imports.get(directory.encode('ascii'), ())
        files = (working_sources(snapshot, root, extra) if revision is None else
                 committed_sources(snapshot, revision, root, extra))
        build_inputs = {PurePosixPath('build.omg')}
        if product_cli and package == 0:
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
    paths = [path for _, path, _ in sources]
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
        'target': 'Alpha', 'entry_unit': entry_unit, 'entry_name': ENTRY_NAME.decode(),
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


def stamp_constructor(tape, executable):
    # The bootstrap helper verifies the seed for this host before stamping.
    subprocess.run(['sh', '-eu', '-c', '''
        OMEGA_REPO_ROOT=$1
        . "$OMEGA_REPO_ROOT/tools/bootstrap/paths.sh"
        . "$OMEGA_REPO_ROOT/tools/bootstrap/alpha/seed_env.sh"
        stamp_seed "$2" "$OMEGA_PATH_ALPHA/$ALPHA_SEED" "$3"
    ''', 'stamp-constructor', str(ROOT), str(tape), str(executable)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=ROOT / 'build/omega-construction/input.bin')
    parser.add_argument('--with-build-sources', action='store_true',
                        help='include package-owned Build sources and entry selections in a closed-set v2 input')
    parser.add_argument('--product-cli', action='store_true',
                        help='capture the hosted CLI instead of the Alpha construction entry')
    producers = parser.add_mutually_exclusive_group()
    producers.add_argument('--compiler', type=Path, help='executable Omega constructor that writes raw tape')
    producers.add_argument('--epsilon-compiler', type=Path,
                           help='compiled Epsilon constructor that writes a framed guest outcome')
    producers.add_argument('--compiler-tape', type=Path, help='Omega constructor tape to run on the Alpha seed')
    parser.add_argument('--output', type=Path, default=ROOT / 'build/omega-construction/omega.tape')
    args = parser.parse_args()
    producer = args.compiler or args.epsilon_compiler or args.compiler_tape
    if producer is not None:
        paths = [args.input, args.input.with_suffix('.json'), args.input.with_suffix('.result.json'),
                 producer, args.output]
        if len({path.resolve() for path in paths}) != len(paths):
            parser.error('the constructor, input, manifests and output need distinct paths')
    wire, manifest = compiler_input(with_build_sources=args.with_build_sources, product_cli=args.product_cli)
    args.input.parent.mkdir(parents=True, exist_ok=True)
    args.input.write_bytes(wire)
    manifest_path = args.input.with_suffix('.json')
    manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
    print(f'compiler closure: {len(manifest["units"])} units, {manifest["source_bytes"]} source bytes; entry {manifest["units"][manifest["entry_unit"]]["path"]}::{ENTRY_NAME.decode()}')
    print(f'input: {args.input} sha256={manifest["input_sha256"]}')
    if producer is None:
        return 0
    compiler = producer.resolve(strict=True)
    compiler_sha = digest(compiler.read_bytes())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    with tempfile.TemporaryDirectory() as temp:
        runner = compiler
        if args.compiler_tape:
            runner = Path(temp) / 'constructor'
            stamp_constructor(compiler, runner)
        runner_sha = digest(runner.read_bytes()) if args.compiler_tape else compiler_sha
        result = subprocess.run([str(runner)], input=wire, capture_output=True, check=False)
    if args.epsilon_compiler:
        producer_kind = 'epsilon-executable'
        tape, outcome = construction_observation(result.stdout, wire, manifest)
    else:
        producer_kind = 'alpha-tape' if args.compiler_tape else 'executable'
        tape, outcome = result.stdout, {}
    current, _ = compiler_input(with_build_sources=args.with_build_sources, product_cli=args.product_cli)
    unchanged = current == wire and digest(compiler.read_bytes()) == compiler_sha
    accepted = result.returncode == 0 and bool(tape) and unchanged
    receipt = {'compiler': str(compiler), 'compiler_kind': producer_kind, 'compiler_sha256': compiler_sha,
               'input_sha256': manifest['input_sha256'], 'elapsed_seconds': time.monotonic() - started,
               'runner_sha256': runner_sha, 'exit': result.returncode, 'stdout_bytes': len(result.stdout),
               'stdout_sha256': digest(result.stdout), 'stderr': result.stderr.decode(errors='replace'),
               'inputs_unchanged': unchanged, 'published': accepted, **outcome}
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
