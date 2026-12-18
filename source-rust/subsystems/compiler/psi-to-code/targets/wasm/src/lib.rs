// We emit validated WebAssembly binaries directly from admitted native inputs
// (`AbstractOperationPlan` + `AdmittedNativeProviders`) for `wasm32`, `wasm64`, and
// `wasm32_wasi_p2` targets. `emit::emit_wasm_module` drives the linear pipeline:
//   1. Compute structural memory layouts (`memory`) and admit explicit imports (`lower::imports_exports`).
//   2. Pre-intern static byte constants so the shadow-stack limit is exact before lowering.
//   3. Lower functions and `suspends?` worker coroutines (`lower`), structure CFGs via Stackifier
//      or `$dispatch` fallback (`cfg`), and run post-lowering Wasm optimizations (`lower::{rotate,
//      arithmetic, reductions}`, `peephole`).
//   4. Serialize canonical `.wasm` bytes (`codec`) and run the mandatory in-process structural
//      validator (`validate`) before returning.
//   5. For `wasm32_wasi_p2`, wrap the validated core module in a Component Model binary and
//      generate its companion `.wit` world (`component`), then validate the component too.

// Scope boundary: zero ambient imports and zero external toolchain dependencies (no `wasm-tools`
// or `wit-bindgen`). Every host import must originate from an admitted settlement in
// `AdmittedNativeProviders`, and every emitted binary is checked by our in-process validator
// before leaving this crate.

pub mod atomics;
pub mod cfg;
pub mod codec;
#[cfg(test)]
mod compact_tests;
pub mod component;
pub mod emit;
pub(crate) mod id_table;
pub mod lower;
pub mod memory;
pub mod memory64;
mod peephole;
pub mod simd;
pub mod validate;

pub(crate) use emit::emit_wasm_module;
pub use emit::{WasmEmitRequest, WasmEmittedOutput};
