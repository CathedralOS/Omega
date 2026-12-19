//! Native forms carry the same structural declarations, view plans and sequence bounds through compilation.

#![deny(clippy::wildcard_enum_match_arm)]
// We package the shared structural type catalog that travels through every
// native lowering stage: type declarations, referent identities, access view
// plans and inputs, optional canonicalized quotient/lifecycle tables, and
// extra layout facts (owned sequence bounds, package witnesses, execution
// owners, and x86_64 vector128 overrides). Every slot is backed by an `Arc`
// initialized from process-wide empty singletons (`OnceLock`) so cloning a
// catalog across stages is a few atomic refcount bumps and no-op builders
// keep pointer identity intact.

// This crate only stores and queries the retained catalog; it does not compute
// byte offsets, validate access backings, or resolve field projections. Those
// queries live in `structural-storage-queries` and the downstream ABI/layout
// stages.
#![forbid(unsafe_code)]

pub mod structural_type_catalog;
