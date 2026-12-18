// Storage lifecycle passes over a constructed `StoragePlan`: `effects` extracts
// operation and terminator storage touches, `consumptions` tracks open
// invariant windows to every consumption point, and `cleanup` folds edge
// cleanup writes into reaching queries.

pub(super) mod cleanup;
pub(super) mod consumptions;
pub(super) mod effects;
