// Host/guest value and outcome vocabulary for Terminal Psi execution.
//
// We group every data type that crosses the interpreter boundary here:
// - `values` defines scalar, structural, and aggregate values and runtime paths.
// - `results` and `entry_results` define normal completion payloads, crashes,
//   and entry result requests.
// - `result_custody` accounts for retained storage bytes across returned values.
// - `errors` defines the interpreter's rejection and malformation errors.
// - `memory_ordering` and `native_code_layouts` carry host-supplied target
//   memory-ordering and code-layout environments.

// Scope boundary: this module only defines the boundary data types and their
// accounting helpers. Staging loans and committing host responses belong to
// `boundary_effects` and `boundary_storage_inputs`.

pub(crate) mod entry_results;
pub(crate) mod errors;
pub(crate) mod memory_ordering;
pub(crate) mod native_code_layouts;
pub(crate) mod result_custody;
pub(crate) mod results;
pub(crate) mod values;
