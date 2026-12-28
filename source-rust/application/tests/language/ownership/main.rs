// Integration test anchor for ownership, borrowing, view sharing, and selected
// cleanup rules. Each submodule drives the compiled `omega` CLI through `program`
// (and `support` for fixture paths) so valid programs verify Psi/native agreement
// and negative twins assert exact `--check` refusals.

// Scope boundary: this binary covers end-to-end ownership and borrow semantics
// that run through the standard `program` harness. Tests requiring standalone
// project staging, `declared_exit`, or Linux C-provider shared libraries live in
// separate test binaries (`owned_record_sequence.rs` and `references/*.rs`).

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod alias_multiplicity;
mod conditional_loan;
mod copied_borrowed_types;
mod indexed_borrow_capture;
mod moved_reference_reads;
mod mutable_slice_shared_argument;
mod nested_record_copies;
mod nested_view_sharing;
mod package_cleanup_decomposition;
mod runtime_element_reference_return;
mod view_transition_copies;
