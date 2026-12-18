// Runtime memory and custody subsystem for the Terminal Psi interpreter.
//
// We group all live runtime storage under this module: accounted byte sequences
// and element views (`bytes_and_views`), cross-component byte loans
// (`component_byte_loans`), affine/linear custody tracking (`custody`), extent
// bookkeeping (`extents`), host/zeroed storage materialization (`materialization`),
// arena backing (`mem_arena`), low-level scalar/row primitives (`primitives`),
// provider-backed storage (`providers`), record and scalar-array tables
// (`records_and_arrays`), reference referents (`references`), and live storage
// access checks (`storage_access`).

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
