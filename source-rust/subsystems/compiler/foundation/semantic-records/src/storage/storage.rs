/*
We define source-authored bit-fragment and record storage geometry
(`authored_storage`), target-supplied carrier layout (`target_carrier_layout`),
atomic cell types (`atomic_cell`), structural place roots and affine
construction coordinates (`structural_places`), reference origin extents
(`reference_origins`), and content conservation projections (`content`).
*/

pub(crate) mod atomic_cell;

pub(crate) mod authored_storage;

#[path = "content/content.rs"]
pub(crate) mod content;

pub(crate) mod reference_origins;

pub(crate) mod structural_places;

pub(crate) mod target_carrier_layout;
