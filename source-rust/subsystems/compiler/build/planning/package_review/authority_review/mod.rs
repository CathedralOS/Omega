// Package-review authority audit models for native execution and unsafe
// authority.
//
// We group the checked authority-review views consumed during package review:
// - `native_execution`: classifies published services that load native images
//   or enter foreign code and records per-operation call paths.
// - `unsafe_authority`: records enabled `UnsafeAtom`s, per-callable native
//   operation / boundary-contract origins, and incoming dependency admissions.

pub(in crate::planning::package_review) mod native_execution;
pub(in crate::planning::package_review) mod terminal_permissions;
pub(in crate::planning::package_review) mod unsafe_authority;
