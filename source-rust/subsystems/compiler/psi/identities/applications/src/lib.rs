#![deny(clippy::wildcard_enum_match_arm)]
// We define the canonical identity records, codecs, and commitment digests
// shared between source publishing and Psi artifact verification:
// - `conformance_identity`: Source-v4 byte framing and commitments for closed
//   conformance and machine applications.
// - `const_value`: length-prefixed canonical constant encodings and identity keys.
// - `callback_declarations`: private callback slot selections and boundary
//   telescopes.
// - `opaque_representations`: selected opaque-representation applications and
//   their commitments.
// - `type_identity`: structured type-identity grammar and package-owner visitor.

// Scope boundary: pure, self-contained identity records and codecs only. No
// source files, mutable symbol tables, or preparation entry points belong here.
#![forbid(unsafe_code)]

pub mod callback_declarations;
pub mod conformance_identity;
pub mod const_value;
pub mod opaque_representations;
pub mod system_boundary;
pub mod type_identity;

#[cfg(test)]
mod tests;
