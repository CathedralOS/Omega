//! Direct WebAssembly emission from admitted native inputs (`AbstractOperationPlan` +
//! `AdmittedNativeProviders`) for `wasm32` / `wasm64` targets.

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
