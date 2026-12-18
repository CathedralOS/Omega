// We host the three storage-oriented foreign-import adapters for Psi execution:
// `allocation` tracks host heap/Wasm linear allocations and budgets,
// `borrowed_storage` stages and decodes native C-layout structs/arrays across
// borrowed structural buffers, and `virtual_memory` maps OS page-allocation
// syscalls (`mmap`/`munmap`, `VirtualAlloc`/`VirtualFree`) onto that same
// allocation ledger.

// Everything here translates foreign ABI calls and native byte layouts into
// checked interpreter buffers or `AllocationValues` entries. Guest-owned
// structural values, affine custody, and reference lifetimes stay in
// `terminal-interpreter`; we never fabricate guest storage outside those
// admitted buffers.

#[path = "allocation/allocation.rs"]
pub(super) mod allocation;
#[path = "borrowed_storage/borrowed_storage.rs"]
pub(super) mod borrowed_storage;
#[path = "virtual_memory.rs"]
pub(super) mod virtual_memory;
