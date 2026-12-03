//! Places, field openings, storage metadata/paths, references, regions, arrays, bytes, source records/views, and content projections.

#[path = "storage/arrays/arrays.rs"]
pub(in crate::read) mod arrays;
pub(in crate::read) mod byte_observations;
pub(in crate::read) mod bytes;
#[path = "storage/content_projections/content_projections.rs"]
pub(in crate::read) mod content_projections;
pub(crate) mod field_openings;
pub(in crate::read) mod fixed_bytes;
pub(in crate::read) mod places;
pub(in crate::read) mod record_parameters;
pub(in crate::read) mod references;
#[path = "storage/regions/regions.rs"]
pub(in crate::read) mod regions;
#[path = "storage/source_records/source_records.rs"]
pub(in crate::read) mod source_records;
pub(in crate::read) mod source_views;
pub(crate) mod storage_metadata;
pub(in crate::read) mod storage_path;
