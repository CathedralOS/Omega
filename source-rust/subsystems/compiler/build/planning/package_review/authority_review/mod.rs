//! Service authority, hosted services, terminal permissions, and unsafe authority review.

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod authority;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod hosted_services;
pub(in crate::planning::package_review) mod native_execution;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod terminal_permissions;
pub(in crate::planning::package_review) mod unsafe_authority;
