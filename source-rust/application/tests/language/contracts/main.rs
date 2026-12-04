#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod short_circuit_match;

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
#[path = "domains/domain_access_field_observations.rs"]
mod domain_access_field_observations;
#[path = "domains/retained_borrow_custody.rs"]
mod retained_borrow_custody;
#[path = "domains/retained_cast_membership.rs"]
mod retained_cast_membership;

#[path = "proofs/proof_goal_form_coverage.rs"]
mod proof_goal_form_coverage;
#[path = "proofs/proof_only_contract_identity.rs"]
mod proof_only_contract_identity;

#[path = "storage/captured_array_cells.rs"]
mod captured_array_cells;
#[path = "storage/evaluated_array_lengths.rs"]
mod evaluated_array_lengths;
#[path = "storage/indexed_slice_reads.rs"]
mod indexed_slice_reads;
#[path = "storage/placed_stable_transfers.rs"]
mod placed_stable_transfers;
#[path = "storage/provider_resident_transfers.rs"]
mod provider_resident_transfers;
