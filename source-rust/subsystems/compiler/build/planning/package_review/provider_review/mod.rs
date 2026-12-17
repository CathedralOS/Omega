//! Calling, native bindings, provider grants/rows/selections, and semantic bindings review.

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod calling;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod native_bindings;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod provider_grants;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod provider_rows;
pub(in crate::planning::package_review) mod providers;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod semantic_bindings;
