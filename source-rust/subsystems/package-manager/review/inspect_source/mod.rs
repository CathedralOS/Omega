// Read-only package-source locator parsing, acquisition, and summary reporting.

mod execution;
mod report;
mod request;

pub use execution::{inspect_package_source, inspect_package_source_locator};
pub use request::{PackageSourceInspectionError, PackageSourceRequest, SourceAdapter};
