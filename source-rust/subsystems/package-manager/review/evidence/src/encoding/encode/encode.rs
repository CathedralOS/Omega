// Canonical package-review framing, semantic row projection, and membership
// traversal over `crate::record` policy structures.
//
// All persistence and validation outputs — binary baselines, canonical text,
// receipt-free policy rows, and source-graph package membership checks — walk
// the exact same encoder functions through `encoder::Encoder`. That single
// traversal guarantees every output shares one field order, tag numbering, and
// aggregate byte/element/depth budget. Subordinate encoders split by evidence
// family (`declarations`, `public_api`, `callable_policy`, `selected_providers`,
// `calling`, `representation`, `terminal_permissions`, and `values`), while
// `type_identity_in_scope` threads enclosing lifetime binder counts into the
// membership observer when encoding declaration signatures.

// Scope boundary: this module only encodes and validates already-constructed
// `crate::record` values. Wire decoding lives in sibling `decode`, and review
// decision rendering or acceptance policy lives outside `evidence`.

mod baseline;
mod callable_policy;
#[path = "calling/calling.rs"]
pub(super) mod calling;
#[path = "declarations/declarations.rs"]
pub(super) mod declarations;
#[path = "encoder/encoder.rs"]
pub(super) mod encoder;
#[path = "membership/membership.rs"]
pub(super) mod membership;
#[path = "policy_rows/policy_rows.rs"]
mod policy_rows;
#[path = "public_api/public_api.rs"]
mod public_api;
mod representation;
#[path = "selected_providers/selected_providers.rs"]
mod selected_providers;
mod terminal_permissions;
#[path = "values/values.rs"]
pub(in crate::encoding) mod values;
#[cfg(test)]
pub(in crate::encoding) use values::effects::encode_synchronous_invocation;

#[cfg(test)]
pub(in crate::encoding) use selected_providers::encode_membership;
#[cfg(test)]
pub(in crate::encoding) use values::providers::encode_compiler_intrinsic_execution;

#[cfg(test)]
pub(in crate::encoding) use values::{encode_primitive_type, encode_scalar_expression};

pub(crate) use policy_rows::runtime_permission_rows;
pub use policy_rows::{
    domain_issuance_row_key, restricted_build_request_acceptance_text,
    restricted_build_request_payload,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageReviewEncodingError {
    message: &'static str,
}

impl PackageReviewEncodingError {
    pub(crate) const fn new(message: &'static str) -> Self {
        Self { message }
    }
}

impl std::fmt::Display for PackageReviewEncodingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.message)
    }
}

impl std::error::Error for PackageReviewEncodingError {}

pub(crate) fn type_identity(
    encoder: &mut encoder::Encoder,
    identity: &crate::record::PackageReviewTypeIdentity,
) -> Result<(), crate::encoding::PackageReviewEncodingError> {
    type_identity_in_scope(encoder, identity, None)
}

pub(in crate::encoding::encode) fn type_identity_in_scope(
    encoder: &mut encoder::Encoder,
    identity: &crate::record::PackageReviewTypeIdentity,
    declared_lifetimes: Option<usize>,
) -> Result<(), crate::encoding::PackageReviewEncodingError> {
    encoder.observe_type_identity(identity.canonical(), declared_lifetimes)?;
    encoder.field("canonical", |encoder| encoder.string(identity.canonical()))
}

#[cfg(test)]
pub(super) use values::contracts::encode_contract_fact;

#[cfg(test)]
pub(super) use values::declarations::encode_proposition_shape;
