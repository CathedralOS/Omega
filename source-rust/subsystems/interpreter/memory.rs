//! Runtime storage, custody, byte sequences, element views, extents,
//! materialization, providers, records/arrays, references, and live storage
//! access checks for the Terminal Psi interpreter.

pub(crate) mod bytes_and_views;
pub(crate) mod component_byte_loans;
pub(crate) mod custody;
pub mod extents;
pub(crate) mod materialization;
pub(crate) mod primitives;
pub(crate) mod providers;
pub(crate) mod records_and_arrays;
pub(crate) mod references;
pub mod storage_access;
