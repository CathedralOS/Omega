// End-to-end integration test binary for call, domain, proof, and storage contracts.
// We mount the `calls/`, `domains/`, `proofs/`, `storage/`, and `short_circuit_match`
// submodules onto the shared `program` and `support` harnesses so each contract form
// is exercised through `--check`, `psi inspect`, Psi interpretation, and native
// build/execution with positive and negative twins.

// We keep single-file and shared-harness contract suites here. Standalone domain
// test binaries in `domains/` that drive their own multi-package or custom project
// staging (`domain_access_authority`, `domain_access_plan_issuers`,
// `named_domain_casts`, `normal_result_membership`, `resident_domain_arguments`)
// remain separate integration test targets beside this file.

// Exercises contract semantics under `wiki/spec/proofs/contracts.md`,
// `wiki/spec/language/domains.md`, and `wiki/spec/resources/`, with fixtures under
// `source-rust/application/tests/fixtures/` and `tests/fixtures/`.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod short_circuit_match;

#[path = "calls/allocator_proofs.rs"]
mod allocator_proofs;
#[path = "calls/copied_invocation_contracts.rs"]
mod copied_invocation_contracts;
#[path = "calls/invokes_entry_ceiling.rs"]
mod invokes_entry_ceiling;
#[path = "calls/lifetime_callback_contracts.rs"]
mod lifetime_callback_contracts;
#[path = "calls/mutable_omission.rs"]
mod mutable_omission;
#[path = "calls/returned_record_fields.rs"]
mod returned_record_fields;

#[path = "domains/constant_domain_qualifications.rs"]
mod constant_domain_qualifications;
#[path = "domains/content_projection_domains.rs"]
mod content_projection_domains;
#[path = "domains/core_each.rs"]
mod core_each;
#[path = "domains/core_memory_bulk.rs"]
mod core_memory_bulk;
#[path = "domains/core_memory_regions.rs"]
mod core_memory_regions;
#[path = "domains/core_memory_resident.rs"]
mod core_memory_resident;
#[path = "domains/domain_access_field_observations.rs"]
mod domain_access_field_observations;
#[path = "domains/erased_custody_and_issuance.rs"]
mod erased_custody_and_issuance;
#[path = "domains/retained_borrow_custody.rs"]
mod retained_borrow_custody;
#[path = "domains/retained_cast_membership.rs"]
mod retained_cast_membership;

#[path = "proofs/proof_goal_form_coverage.rs"]
mod proof_goal_form_coverage;
#[path = "proofs/proof_only_contract_identity.rs"]
mod proof_only_contract_identity;
#[path = "proofs/recursive_contracts_and_math_defs.rs"]
mod recursive_contracts_and_math_defs;

#[path = "storage/captured_array_cells.rs"]
mod captured_array_cells;
#[path = "storage/evaluated_array_lengths.rs"]
mod evaluated_array_lengths;
#[path = "storage/indexed_entry.rs"]
mod indexed_entry;
#[path = "storage/indexed_slice_reads.rs"]
mod indexed_slice_reads;
#[path = "storage/packed_simd_postconditions.rs"]
mod packed_simd_postconditions;
#[path = "storage/placed_stable_transfers.rs"]
mod placed_stable_transfers;
#[path = "storage/provider_resident_transfers.rs"]
mod provider_resident_transfers;
