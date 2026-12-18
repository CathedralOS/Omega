// Build planning orchestration: source preparation, product opening, package
// review, host exit observation, registered tests, and wave scheduling.
//
// We group the planning-stage subsystems that prepare checked Build inputs and
// interpret their outcomes:
// - `source`: captures and validates Build and Product source inputs.
// - `product`: opens selected Product targets and their build plans.
// - `package_review`: audits package authorities, native execution, and unsafe
//   operations.
// - `native_entry` / `observations`: bounds and interprets native child process
//   execution and exit/trap statuses.
// - `registered_tests`: plans and compares registered Build/Psi tests.
// - `wave_scheduler`: schedules independent Build waves across dependencies.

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
