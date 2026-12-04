//! Call projections, callable envelopes and values, synchronous calls, entry values, and call completion judgments.

pub mod call_projection;
pub mod callable_envelopes;
#[path = "invocations/callable_values/callable_values.rs"]
pub mod callable_values;
pub mod calls;
pub mod entry_values;
pub mod external_completions;
pub mod normal_completion;
#[path = "invocations/synchronous_calls/synchronous_calls.rs"]
pub mod synchronous_calls;
