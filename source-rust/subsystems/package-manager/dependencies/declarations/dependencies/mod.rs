// Dependency row projection and conservative editing for `build.omg`.
//
// `read` retains executed dependency ledgers and parses the narrow edit windows we can
// safely inspect from source; `edit` plans digest-bound additions and Git revision updates
// against those projected rows and re-projects the result before accepting an automatic edit.

#[path = "edit/edit.rs"]
pub(crate) mod edit;
#[path = "read/read.rs"]
pub(crate) mod read;

pub(crate) use edit::{BuildDependencyEditPlan, BuildFileReplacement};
pub use read::DependencyPurpose;
pub(crate) use read::DependencySourceRequest;
pub(crate) use read::PackageSelection;
