//! Publish source selections, entry metadata and package review facts with the checked code.

pub(crate) mod entry;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) mod package_review;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) mod publication;
#[cfg(feature = "legacy-typed-trees")]
#[path = "selection_publication/selection_publication.rs"]
pub(crate) mod selection_publication;
pub(crate) mod selections;
