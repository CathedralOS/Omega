// Bounded recovery of canonical rows, source envelopes, and inert package policy.
//
// We validate canonical framing for local reconstruction and delegate typed policy decoding
// to `policy/`, restoring receipt-free policy records under `PackagePolicyRecoveryLimits`
// without compiler replay.

// We do not produce package-review comparison rows; that responsibility stays in `encode`.

use super::PackagePolicyRecoveryLimits;

#[path = "policy/policy.rs"]
mod policy;

pub(crate) use policy::{PackagePolicyRecoveryError, PackagePolicyRecoveryUsage};
