/*
    Boundary values, results, entry result requests, result custody accounting,
    error types, memory ordering, and native code layout environments.

    We define the scalar, structural, and aggregate values that cross between
    an admitted Terminal Psi execution and its embedding host, along with the
    status, crash, and error vocabulary reported at boundaries.
*/

pub(crate) mod entry_results;
pub(crate) mod errors;
pub(crate) mod memory_ordering;
pub(crate) mod native_code_layouts;
pub(crate) mod result_custody;
pub(crate) mod results;
pub(crate) mod values;
