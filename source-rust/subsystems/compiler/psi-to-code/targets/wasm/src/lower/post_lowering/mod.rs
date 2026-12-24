//! Post-lowering Wasm-to-Wasm passes (`arithmetic`, `reductions`, `rotate`).

pub(in crate::wasm::lower) mod arithmetic;
pub(in crate::wasm::lower) mod reductions;
pub(in crate::wasm::lower) mod rotate;
