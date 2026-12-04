//! Publish source selections, entry metadata and package review facts with the checked code.

pub(crate) mod entry;
pub(crate) mod package_review;
pub(crate) mod publication;
#[path = "selection_publication/selection_publication.rs"]
pub(crate) mod selection_publication;
pub(crate) mod selections;
