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
