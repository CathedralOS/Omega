//! Build source preparation, product opening, package review, observations, and registered tests.

pub(crate) mod native_entry;
pub mod observations;
#[path = "package_review/package_review.rs"]
pub(crate) mod package_review;
#[path = "product/product.rs"]
pub(crate) mod product;
#[path = "registered_tests/registered_tests.rs"]
pub(crate) mod registered_tests;
#[path = "source/source.rs"]
pub(crate) mod source;
pub mod wave_scheduler;
