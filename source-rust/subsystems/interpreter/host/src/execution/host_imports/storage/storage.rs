//! Host allocation and borrowed storage layout-staging adapters.

#[path = "allocation/allocation.rs"]
pub(super) mod allocation;
#[path = "borrowed_storage/borrowed_storage.rs"]
pub(super) mod borrowed_storage;
#[path = "virtual_memory.rs"]
pub(super) mod virtual_memory;
