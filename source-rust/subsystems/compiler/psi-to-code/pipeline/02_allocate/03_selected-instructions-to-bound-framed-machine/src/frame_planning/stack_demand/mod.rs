// We project static physical stack extents and call-graph edges (`PhysicalStackProgram`)
// from allocated instructions, frame geometry, and closed call contracts before
// any body or frame bytes are encoded.
//
// `physical.rs` implements both whole-program (`plan_physical_stack_program`) and
// entry-specific (`plan_physical_stack_program_for_entry`) stack-demand planning.

mod physical;
pub(crate) use physical::{StreamedStackAcc, capture_streamed_function};
pub use physical::{
    StreamedStackFunctionRecord, finalize_physical_stack_program, plan_physical_stack_program,
    plan_physical_stack_program_for_entry,
};
