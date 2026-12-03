/*
We implement displacement address folding (`address_fold`) for memory
consumers reading an `AddressOffset` result, and byte-exact stored-load
forwarding (`load_forwarding`) when reconstructed alias and path facts prove a
prior store still governs a subsequent read.
*/

pub(crate) use crate::selected_rewrites::rewrites::*;

#[path = "address_and_load_rewrites/address_fold/address_fold.rs"]
pub(crate) mod address_fold;

#[path = "address_and_load_rewrites/load_forwarding/load_forwarding.rs"]
pub(crate) mod load_forwarding;
