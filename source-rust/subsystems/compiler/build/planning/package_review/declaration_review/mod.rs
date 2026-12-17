//! Callable, carried-type, contract, declaration, domain, numeric, service, telescope, and trait review.

#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod callables;
pub(in crate::planning::package_review) mod carried_types;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod contracts;
pub(in crate::planning::package_review) mod declarations;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod domains;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod numeric;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod representations;
pub(in crate::planning::package_review) mod services;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod telescope;
#[cfg(feature = "legacy-typed-trees")]
pub(in crate::planning::package_review) mod traits;
