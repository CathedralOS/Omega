// Capability token held exclusively by Stage 05 when binding a lowered
// `TerminalCompilation` to its `SourceFreePublicationSource` via
// `LoweredSourceFreePublication::from_lowering`. The private unit field
// prevents any other crate from forging a token, and `./target/release/xtask check-boundary`
// restricts which crates may depend on this issuer module; downstream
// consumers depend only on `lowered-source-publication`, which never hands the
// token back out.
#![forbid(unsafe_code)]

pub struct LoweringIssuer(());
pub const LOWERING: LoweringIssuer = LoweringIssuer(());
