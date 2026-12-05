//! Host allocation and borrowed storage layout-staging adapters.

#[path = "storage/allocation/allocation.rs"]
pub(super) mod allocation;
#[path = "storage/borrowed_storage/borrowed_storage.rs"]
pub(super) mod borrowed_storage;
#[path = "storage/virtual_memory.rs"]
pub(super) mod virtual_memory;
