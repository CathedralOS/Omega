// Capability token held exclusively by Stage 04 while freezing the prepared
// representation its passes completed. The private unit field prevents other
// crates from minting `PreparationIssuer`, and consumers depend only on
// `prepared-source`, which never returns the capability.
#![forbid(unsafe_code)]

pub struct PreparationIssuer(());
pub const PREPARATION: PreparationIssuer = PreparationIssuer(());
