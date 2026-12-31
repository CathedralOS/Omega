// We lower an admitted `AbstractOperationPlan` into Wasm `DefinedFunction`s, indirect-call table
// entries, and explicit import/export metadata. `functions::function::lower_plan_functions` drives
// the pass:
//   1. Compute Wasm signatures and `sret` conventions (`functions::function::compute_function_meta`)
//      and assign 1-based table 0 slots for indirect callables (`slot 0` stays null).
//   2. Topologically sort `suspends?` / `FixedActivation` worker coroutines (`operations::ops_ext`)
//      and lower each into a resumable `worker_step(ctrl_ptr) -> i32` state machine
//      (`functions::{coroutine, activation}`) so inner workers establish exact retained-buffer sizes
//      before their callers.
//   3. Lower ordinary functions (`functions::function`, `operations::{ops, ops_ext}`, `scalar`,
//      `integer_arithmetic`, `storage`, optional `vectorize`), structure CFGs via `crate::wasm::cfg`,
//      and inject shadow-stack prologues/epilogues.
//   4. When `WasmPostLoweringOptimizations` is enabled, run post-lowering Wasm-to-Wasm passes in
//      `post_lowering/`: `rotate::select_rotates`, `arithmetic::expose_arithmetic`, and
//      `reductions::lower_reductions`.

// Directory map (mirrors `source/subsystems/compiler/psi-to-code/targets/wasm/lowering/`):
// - `functions/`: function lowering (`function`), coroutines (`coroutine`), activation frames
//   (`activation`), and imports/exports (`imports_exports`).
// - `operations/`: core and extended operation lowering (`ops`, `ops_ext`).
// - `post_lowering/`: post-lowering Wasm-to-Wasm passes (`arithmetic`, `reductions`, `rotate`).
// - `vectorize/` + `vectorize.rs`: SIMD loop vectorization.
// - root: `const_data.rs`, `scalar.rs`, `storage.rs`, and `integer_arithmetic.rs`.

// Scope boundary: this module produces structured `DefinedFunction` IR only. Binary encoding
// (`codec`), peephole compaction (`peephole`), validation (`validate`), and Component Model
// wrapping (`component`) happen in `crate::wasm::emit`.

pub(crate) mod const_data;
pub mod functions;
mod integer_arithmetic;
pub(crate) mod operations;
mod post_lowering;
pub mod scalar;
pub mod storage;
mod vectorize;

pub(crate) use functions::coroutine;
pub use functions::{activation, function, imports_exports};
pub(crate) use operations::{ops, ops_ext};
use post_lowering::{arithmetic, reductions, rotate};

pub use function::CompiledFunctionMeta;
pub(crate) use function::lower_plan_functions;
pub use imports_exports::{
    AdmittedWasmImport, WasmExportSpec, WasmImportPlan, collect_foreign_exports,
    collect_provider_exports, intern_type_vec,
};
