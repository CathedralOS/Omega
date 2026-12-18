// Selected-instruction rewrites for memory addressing and loads.
// `address_fold` folds a preceding `AddressOffset` displacement into a
// subsequent load, store, or chained `AddressOffset` when the target encoding
// admits the combined offset. `load_forwarding` replaces a load with a register
// copy or zero-extension when backward CFG analysis proves a prior store or
// identical load governs the exact byte extent with no intervening alias or
// barrier.

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "address_fold/address_fold.rs"]
pub(crate) mod address_fold;

#[path = "load_forwarding/load_forwarding.rs"]
pub(crate) mod load_forwarding;
