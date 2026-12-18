// Anchor for WebAssembly linear-memory partitioning and structural type layout.
//
// `arena.rs` owns the flat linear-memory address map shared across `wasm32`
// and `wasm64`:
// - `0x0000..0x0400`: null guard region left unallocated so low-address bugs
//   do not alias static data.
// - `0x0400..data_end`: aligned, zero-copy deduplicated immutable static blobs
//   (emitted as an active segment for unshared memory, or a passive segment
//   initialized once via a 4-byte flag just past `data_end` for shared memory).
// - `stack_limit..stack_base`: 16-byte-aligned 1 MiB downward-growing shadow
//   stack tracked by mutable global 0 (`GLOBAL_STACK_POINTER`).
// - `heap_base..`: page-aligned (`64 KiB`) initial heap cursor tracked by
//   mutable global 1 (`GLOBAL_HEAP_CURSOR`), with at least one writable page
//   reserved in the initial memory limits. Shared memory also reserves mutable
//   global 2 (`GLOBAL_INIT_ONCE`).
//
// `layout.rs` resolves `StructuralTypeDeclaration`s into target-width byte
// sizes, alignments, record field offsets, tagged-union (`Sum` / `Mixed` /
// `TargetSum`) tag and payload offsets, fat slice descriptors, and
// `ScalarReferenceLayout`s using the target pointer width (4 bytes on `wasm32`,
// 8 bytes on `wasm64`).

pub mod arena;
pub mod layout;

pub use arena::{
    GLOBAL_HEAP_CURSOR, GLOBAL_INIT_ONCE, GLOBAL_STACK_POINTER, MemoryArena, MemoryLayout,
    NULL_GUARD_END, SHADOW_STACK_ALIGN, WASM_PAGE_BYTES, align_up,
};
pub use layout::{
    WasmFieldLayout, WasmLayouts, WasmSumCaseLayout, WasmTypeLayout, WasmTypeLayoutKind,
};
