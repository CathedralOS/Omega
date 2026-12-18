// Unforgeable capability token gating complete body-plan publication.
//
// `LoweringIssuer` has a private unit field and is only exposed as the single
// `TARGET_LOWERING` constant from this crate. Only target lowering depends on
// this crate, so downstream consumers of a published `body-plan` can trust
// that its invariants were established by lowering rather than constructed
// ad hoc.
#![forbid(unsafe_code)]

pub struct LoweringIssuer(());
pub const TARGET_LOWERING: LoweringIssuer = LoweringIssuer(());
