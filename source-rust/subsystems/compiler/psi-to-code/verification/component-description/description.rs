// We decode a component's published `OMGCMPD\0` carrier (`wire_format.rs`),
// independently reconstruct its entries, exports, outgoing authority, custody
// constraints, and service bounds directly from the embedded canonical Psi
// artifact (`inventory.rs`), authenticate any retained v8 provider-plan
// preimages (`retained_plan.rs`), and cross-check every published roster
// against those derived facts (`verification.rs`). On success we return a
// `VerifiedComponent` whose closure digest commits to both the exact
// description bytes and the caller's verification profile.
//
// We intentionally stop at structural and cryptographic fidelity against the
// embedded Psi artifact: decoding a retained provider plan authenticates its
// commitment and schema without minting a `ProviderPlan` or granting
// execution authority, and consumer assumption acceptance is owned by the
// caller (`Exact` for standalone verification, or `PendingConsumerAcceptance`
// when root Product admission compares the component's assumption rows
// against its lock).

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
pub mod inspection;
pub mod inventory;
pub mod records;
pub mod retained_plan;
mod verification;
mod wire_format;

pub use inspection::{InspectedComponent, inspect_component};
pub use records::{COMPONENT_DESCRIPTION_SCHEMA, DescribeError};
pub use verification::{
    AcceptedComponentAssumptions, ComponentVerificationRejection, ComponentVerificationRequest,
    VerifiedComponent, verify_component,
};
#[cfg(test)]
pub use wire_format::decode_component_description;
pub use wire_format::{
    decode_component_description_with_artifact, encode_component_description,
    encode_component_description_checked,
};

#[cfg(test)]
mod tests;
