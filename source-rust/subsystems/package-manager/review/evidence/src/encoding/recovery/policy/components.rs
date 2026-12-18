// Top-level canonical policy component decoders.
//
// We organize the seven component recovery submodules (`baseline`, `conformance`, `external`,
// `public_api`, `representation`, `selected_providers`, and `terminal_permissions`) that
// reconstruct inert policy records from their magic-framed canonical byte envelopes.

use super::*;

pub(in crate::encoding::recovery) mod baseline;
pub(in crate::encoding::recovery) mod conformance;
pub(in crate::encoding::recovery) mod external;
pub(in crate::encoding::recovery) mod public_api;
pub(in crate::encoding::recovery) mod representation;
pub(in crate::encoding::recovery) mod selected_providers;
pub(in crate::encoding::recovery) mod terminal_permissions;
