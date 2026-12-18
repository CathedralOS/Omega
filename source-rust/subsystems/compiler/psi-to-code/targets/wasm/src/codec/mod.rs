// We own the core WebAssembly binary IR (`WasmModule`, `Instruction`, section types) and its
// zero-dependency encoder (`leb128` + `module`). `WasmModule::encode` emits standard sections in
// canonical spec order into reused scratch buffers, run-length encodes function locals, inserts
// a `DataCount` section whenever passive segments or bulk-memory data ops are present, and packs
// SIMD (`0xFD`) and Atomics (`0xFE`) immediates inline via `PrefixedImm` to avoid per-instruction
// heap allocations.

// Scope boundary: this module encodes core Wasm modules only (no Component Model framing, which
// lives in `crate::wasm::component::model`, and no structural validation, which lives in
// `crate::wasm::validate`).

pub mod leb128;
pub mod module;

pub use leb128::CodecError;
pub use module::*;
