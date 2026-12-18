// This file is the integration-test anchor for language conformance semantics. We
// mount the shared `program` harness from `tests/support/program.rs` so each
// submodule can stage Omega sources, run `omega --check`, and verify silent return
// agreement across Psi and native execution. The submodules cover general evidence
// citation, implementation value identity, inherited operation-record fields,
// operation-record completion and refinement, and same-family record transport.

// Standalone conformance suites that need custom build plans, provider selection,
// or fixture directories (`boundary_slot_views.rs`, `policy_operators.rs`) run as
// separate integration targets instead of sharing the single-program harness here.

#[path = "../../support/program.rs"]
mod program;

mod dispatch;
mod general_evidence_citation;
mod implementation_value_identity;
mod inherited_operation_record_fields;
mod operation_record_completion;
mod same_family_record_transport;
