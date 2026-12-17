//! Validate evaluated named constants against their source calls and canonical values.
pub(crate) mod side_table;

// Sorted symbol lists keep full arena handles (including generation), so local
// arrays index into those lists rather than by global symbol ID.
