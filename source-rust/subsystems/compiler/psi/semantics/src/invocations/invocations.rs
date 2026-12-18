// This module owns every semantic judgment about calling and completing a
// machine in Terminal Psi. We split the work by what an invocation touches:
// `calls` handles direct, indirect, nominal, evidence, conformance, and owned-
// activation call sites; `callable_values` and `callable_envelopes` track
// first-class machine values and their operational envelopes; `call_projection`
// projects callee contracts into caller frames; `synchronous_calls` checks
// synchronous call-graph conditions; `entry_values` defines the scalar and
// structural values a receiver supplies at an entry; and `normal_completion`
// and `external_completions` validate how bodies return or exit the process.
//
// Each submodule answers target-neutral questions over a `TerminalModule` (or
// a borrowed view of it) so both source checking and artifact reception run the
// same judgments without duplicating rules across stages.

pub mod call_projection;
pub mod callable_envelopes;
#[path = "callable_values/callable_values.rs"]
pub mod callable_values;
pub mod calls;
pub mod entry_values;
pub mod external_completions;
pub mod normal_completion;
#[path = "synchronous_calls/synchronous_calls.rs"]
pub mod synchronous_calls;
