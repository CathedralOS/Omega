// Canonical byte production and bounded recovery for package-review evidence.
//
// We own stable binary and text framing across the composed package policy baseline and its
// six individual policy components (`external-supply`, `calling`, `representation`,
// `selected-provider`, `terminal-permission`, and `callable`). Each policy envelope carries
// its own NUL-terminated magic header, while all components and normalized rows share one
// schema version (`PACKAGE_POLICY_BASELINE_VERSION`) and one set of recovery limits.

// Our encoders and recovery readers only consume and produce inert evidence under explicit
// byte, sequence-element, owned-storage, and nesting budgets. We never inspect live compiler
// state or decide admission authority here.

#[path = "encode/encode.rs"]
mod encode;
mod intrinsic_tags;
mod limits;
#[cfg(any(test, feature = "full-policy-recovery"))]
mod recovery;
pub use encode::membership::{
    MalformedIdentityExcerpt, PackagePolicyMembershipError, PackagePolicyMembershipFailure,
    PackagePolicyMembershipLimits,
};
pub(crate) use encode::runtime_permission_rows;
pub use encode::{
    domain_issuance_row_key, restricted_build_request_acceptance_text,
    restricted_build_request_payload,
};

pub use limits::PackagePolicyRecoveryLimits;
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use recovery::{PackagePolicyRecoveryError, PackagePolicyRecoveryUsage};

// Version 82 retains executed boundary acceptances independently of provider plans.
pub const PACKAGE_POLICY_BASELINE_VERSION: u16 = 82;
pub(crate) const PACKAGE_POLICY_BASELINE_MAGIC: &[u8] = b"OMEGA-PACKAGE-POLICY\0";

pub(crate) const EXTERNAL_SUPPLY_POLICY_MAGIC: &[u8] = b"OMEGA-EXTERNAL-SUPPLY-POLICY\0";

pub(crate) const CALLING_POLICY_MAGIC: &[u8] = b"OMEGA-CALLING-POLICY\0";

pub(crate) const REPRESENTATION_POLICY_MAGIC: &[u8] = b"OMEGA-REPRESENTATION-POLICY\0";

pub(crate) const SELECTED_PROVIDER_POLICY_MAGIC: &[u8] = b"OMEGA-SELECTED-PROVIDER-POLICY\0";

pub(crate) const TERMINAL_PERMISSION_POLICY_MAGIC: &[u8] = b"OMEGA-TERMINAL-PERMISSION-POLICY\0";

pub(crate) const CALLABLE_POLICY_MAGIC: &[u8] = b"OMEGA-CALLABLE-POLICY\0";

pub use encode::PackageReviewEncodingError;
