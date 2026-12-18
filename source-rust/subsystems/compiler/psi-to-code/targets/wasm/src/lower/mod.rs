// We lower an admitted `AbstractOperationPlan` into Wasm `DefinedFunction`s, indirect-call table
// entries, and explicit import/export metadata. `function::lower_plan_functions` drives the pass:
//   1. Compute Wasm signatures and `sret` conventions (`function::compute_function_meta`) and
//      assign 1-based table 0 slots for indirect callables (`slot 0` stays null).
//   2. Topologically sort `suspends?` / `FixedActivation` worker coroutines (`ops_ext`) and
//      lower each into a resumable `worker_step(ctrl_ptr) -> i32` state machine (`coroutine`,
//      `activation`) so inner workers establish exact retained-buffer sizes before their callers.
//   3. Lower ordinary functions (`function`, `ops`, `ops_ext`, `scalar`, `integer_arithmetic`,
//      `storage`, optional `vectorize`), structure CFGs via `crate::wasm::cfg`, and inject
//      shadow-stack prologues/epilogues.
//   4. When `WasmPostLoweringOptimizations` is enabled, run post-lowering Wasm-to-Wasm passes:
//      `rotate::select_rotates`, `arithmetic::expose_arithmetic`, and `reductions::lower_reductions`.

// Scope boundary: this module produces structured `DefinedFunction` IR only. Binary encoding
// (`codec`), peephole compaction (`peephole`), validation (`validate`), and Component Model
// wrapping (`component`) happen in `crate::wasm::emit`.

pub mod activation;
mod arithmetic;
pub(crate) mod coroutine;
pub mod function;
pub mod imports_exports;
mod integer_arithmetic;
pub(crate) mod ops;
pub(crate) mod ops_ext;
mod reductions;
mod rotate;
pub mod scalar;
pub mod storage;
mod vectorize;

pub use function::CompiledFunctionMeta;
pub(crate) use function::lower_plan_functions;
pub use imports_exports::{
    AdmittedWasmImport, WasmExportSpec, WasmImportPlan, collect_foreign_exports, intern_type_vec,
};
