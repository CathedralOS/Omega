// Calling-side target vocabulary: boundary realizations (`boundary`), call-site contracts
// (`call_contracts`), call-shape and origin validation (`call_validation`), call operands and
// targets (`calls`), fixed-activation bindings (`fixed_activation`), and lowered function ABIs
// (`function_abi`).

#[path = "calling/boundary/boundary.rs"]
pub mod boundary;
pub mod call_contracts;
pub(crate) mod call_validation;
pub mod calls;
pub(crate) mod fixed_activation;
pub mod function_abi;
