// Integration test anchor for numeric semantics, cross-carrier integer order proofs,
// and partial- or wide-width fixed integer operations. Each submodule drives the
// compiled `omega` CLI through `program` (and `support` for fixture paths) so every
// positive case verifies agreement between Psi interpretation and native execution,
// while negative twins assert exact `--check` refusals.

// Scope boundary: this binary exercises end-to-end CLI checking, Psi runs, and native
// builds through the public `omega` entry point. Unit tests for internal prover tables,
// wire encoding, or codegen helpers belong in their owning compiler crates instead.

#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

mod anonymous_integer_landing;
mod executable_quotients;
mod mathematical_exports;
mod partial_mathematics;
mod proof_boundaries;
mod unsized_boolean;

#[path = "order/mixed_integer_order.rs"]
mod mixed_integer_order;
#[path = "order/order_case_splits.rs"]
mod order_case_splits;
#[path = "order/out_of_reach_bound_search.rs"]
mod out_of_reach_bound_search;

#[path = "words/contract_shifts.rs"]
mod contract_shifts;
#[path = "words/fixed_word_arithmetic.rs"]
mod fixed_word_arithmetic;
#[path = "words/right_shift_tokens.rs"]
mod right_shift_tokens;
#[path = "words/wide_width_integers.rs"]
mod wide_width_integers;
#[path = "words/width_indexed_calls.rs"]
mod width_indexed_calls;
#[path = "words/word_integer_conversions.rs"]
mod word_integer_conversions;
#[path = "words/word_saturation.rs"]
mod word_saturation;
#[path = "words/word_storage.rs"]
mod word_storage;
#[path = "words/word_trapping.rs"]
mod word_trapping;
#[path = "words/wrapping_shift_counts.rs"]
mod wrapping_shift_counts;
