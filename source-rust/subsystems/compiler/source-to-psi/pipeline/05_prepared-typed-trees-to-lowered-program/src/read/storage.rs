//! Places, field openings, storage metadata/paths, references, regions, arrays, bytes, source records/views, and content projections.

pub(in crate::read) mod arrays;
pub(in crate::read) mod byte_observations;
pub(in crate::read) mod bytes;
pub(in crate::read) mod content_projections;
pub(crate) mod field_openings;
pub(in crate::read) mod fixed_bytes;
pub(in crate::read) mod places;
pub(in crate::read) mod record_parameters;
pub(in crate::read) mod references;
pub(in crate::read) mod regions;
pub(in crate::read) mod source_records;
pub(in crate::read) mod source_views;
pub(crate) mod storage_metadata;
pub(in crate::read) mod storage_path;
