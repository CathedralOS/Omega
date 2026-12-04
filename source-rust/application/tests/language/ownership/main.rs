#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod alias_multiplicity;
mod copied_borrowed_types;
mod indexed_borrow_capture;
mod moved_reference_reads;
mod mutable_slice_shared_argument;
mod nested_record_copies;
mod nested_view_sharing;
mod package_cleanup_decomposition;
mod runtime_element_reference_return;
mod view_transition_copies;
