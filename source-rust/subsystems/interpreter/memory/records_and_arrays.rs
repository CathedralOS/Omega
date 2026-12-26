// Record construction staging, packed scalar arrays, and identity-bounded
// structural storage tables in the Terminal Psi interpreter.
//
// We split composite runtime memory into three cooperating modules:
// - `record` stages record, array, and owned-value payloads into a detached
//   `ConstructorStorage` under paid row reservations before publishing them
//   atomically into execution tables.
// - `scalar_array` stores packed scalar arrays as copy-on-write `ScalarCell`
//   buffers, tracks frame bindings and element loans, and executes packed SIMD
//   integer/float operations.
// - `structural_storage` indexes rows by allocation and path, handles boundary
//   storage contents, and releases backing rows at the end of the last
//   owning binding or projected loan.

#[path = "records_and_arrays/scalar_array/scalar_array.rs"]
pub(crate) mod scalar_array;
#[path = "records_and_arrays/structural_storage/structural_storage.rs"]
pub(crate) mod structural_storage;

#[path = "records_and_arrays/record/record.rs"]
pub(crate) mod record;
