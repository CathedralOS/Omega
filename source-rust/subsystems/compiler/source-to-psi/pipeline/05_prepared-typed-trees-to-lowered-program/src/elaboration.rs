//! Orchestrate reading, witness construction, body lowering, and storage-plan
//! finalization for Stage 05.

mod finish;
mod forms;
mod program;
mod storage;
mod witnesses;

#[cfg(test)]
pub(crate) use finish::{capture_source_questions, finish_reading};
pub(crate) use forms::{
    CalleeSummaries, CalleeSummary, elaborate_source_for, is_generic_template,
    prepare_generic_forms, read_bodies, template_of,
};
#[cfg(any(test, feature = "test-support"))]
pub use forms::{
    elaborate, elaborate_alternatives, elaborate_closure, elaborate_for, elaborate_generic,
    elaborate_generic_forms,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use program::lower_generic;
#[cfg(test)]
pub(crate) use program::lower_program;
pub(crate) use program::prepare_call_components;
#[cfg(any(test, feature = "test-support"))]
pub use program::{lower_bodies, lower_generic};
#[cfg(test)]
pub(crate) use storage::install_storage_plan;
#[cfg(any(test, feature = "test-support"))]
pub use witnesses::{CallableDeclaration, elaborate_callable_witness, elaborate_witness};
pub(crate) use witnesses::{
    WitnessInputs, callable_refinement_body, prepare_callback_witness, prepare_witness,
    selected_witness_is_declared,
};
