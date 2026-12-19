#![deny(clippy::wildcard_enum_match_arm)]
// Semantic provenance, work-settlement, ownership, provider-call, and proved
// value-range / fact-transport evidence carried through native lowering.
//
// Once Stage 03 certifies a `TerminalModule`, native admission distills the
// facts that later stages need without re-reading source or the full checked
// module: operation/edge provenance and ownership events (`provenance`),
// boundary-completion claim sources (`completion_claims`), admitted provider
// call records (`provider_calls`), immutable SSA entry intervals and parameter
// orderings (`value_ranges`), and opt-in `Arc`-backed provenance/boundary
// accounting tables (`fact_transport`).
//
// Scope boundary: this crate owns target-neutral evidence records and their
// sound interval/order transfer functions only. It does not import
// `selected-instructions` or `aegraph` types (physical carriers are represented
// as tagged `u32` handles in `fact_transport`).
#![forbid(unsafe_code)]

pub mod completion_claims;
pub mod fact_transport;
pub mod provenance;
pub mod provider_calls;
pub mod value_ranges;
