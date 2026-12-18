// Framing primitives for untrusted policy recovery: binary reader, named-text
// reconstruction, identity decoders, and resource accounting.
//
// `reader` enforces input-byte, field-byte, sequence-element, nesting-depth,
// and owned-storage budgets on binary streams; `text` lowers named-text
// framing back into canonical binary under the same owned-storage ceiling and
// rerenders to check field names; `identity` decodes package keys, nominal
// owners, and target contexts; and `policy_recovery_accounting` defines the
// usage counters and fixed, non-echoing error variants shared across recovery.

use super::*;

pub(in crate::encoding::recovery) mod identity;
pub(in crate::encoding::recovery) mod policy_recovery_accounting;
pub(in crate::encoding::recovery) mod reader;
pub(in crate::encoding::recovery) mod text;
