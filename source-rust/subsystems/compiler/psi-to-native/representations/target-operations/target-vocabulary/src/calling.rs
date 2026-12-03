//! Target call contracts, boundary realizations, fixed activations, function ABIs, and call validation.

#[path = "calling/boundary/boundary.rs"]
pub mod boundary;
pub mod call_contracts;
pub(crate) mod call_validation;
pub mod calls;
pub(crate) mod fixed_activation;
pub mod function_abi;
