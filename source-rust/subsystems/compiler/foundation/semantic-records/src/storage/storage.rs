// We group the storage-geometry and place/content vocabulary records here:
// - `authored_storage`: source-authored record sizes, alignments, and
//   bit-fragment transfer recipes.
// - `target_carrier_layout`: target-supplied pointer, descriptor, and case-tag
//   byte sizes and alignments.
// - `atomic_cell`: scalar types permitted inside atomic cells.
// - `structural_places`: roots of structural places and affine construction
//   coordinates.
// - `reference_origins`: extent classification for reference origins.
// - `content`: content-algebra projections, place paths, and canonical
//   conservation equations.

pub(crate) mod atomic_cell;

pub(crate) mod authored_storage;

#[path = "content/content.rs"]
pub(crate) mod content;

pub(crate) mod reference_origins;

pub(crate) mod structural_places;

pub(crate) mod target_carrier_layout;
