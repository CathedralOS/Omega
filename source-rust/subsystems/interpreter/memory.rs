//! Runtime storage, custody, byte sequences, element views, extents,
//! materialization, providers, records/arrays, references, and live storage
//! access checks for the Terminal Psi interpreter.

pub(crate) mod bytes_and_views;
pub(crate) mod component_byte_loans;
#[path = "memory/custody/custody.rs"]
pub(crate) mod custody;
#[path = "memory/extents/extents.rs"]
pub mod extents;
#[path = "memory/materialization/materialization.rs"]
pub(crate) mod materialization;
pub mod mem_arena;
pub(crate) mod primitives;
#[path = "memory/providers/providers.rs"]
pub(crate) mod providers;
pub(crate) mod records_and_arrays;
pub(crate) mod references;
#[path = "memory/storage_access/storage_access.rs"]
pub mod storage_access;
