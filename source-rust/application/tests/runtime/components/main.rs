#[path = "../../support/components.rs"]
mod components;
#[path = "../../support/project.rs"]
mod project;

mod deferred_readiness;
mod independent_atomic_store;
mod independent_compared_inputs;
mod independent_component;
mod independent_conditional_store;
mod independent_guard_factory;
mod independent_guard_order;
mod independent_guarded_word;
mod independent_returned_guard;
mod independent_scalar_results;
mod independent_scalar_samples;
mod request_reply;
