//! Input projections for byte concatenations, owners, views, and folded literals.

pub(crate) mod byte_concatenation_input;
pub(crate) mod byte_owner_input;
#[path = "established_view_input/established_view_input.rs"]
pub(crate) mod established_view_input;
pub(crate) mod literal_compare_input;
