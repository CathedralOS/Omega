/*
    Record construction staging, packed scalar arrays, and identity-bounded
    structural storage tables in the Terminal Psi interpreter.

    We stage record and array constructor payloads under paid row reservations,
    preserve independent common and case-payload field namespaces, and retire
    replaced or disposed subtrees cleanly.
*/

#[path = "records_and_arrays/scalar_array/scalar_array.rs"]
pub(crate) mod scalar_array;
#[path = "records_and_arrays/structural_storage/structural_storage.rs"]
pub(crate) mod structural_storage;

#[path = "records_and_arrays/record/record.rs"]
pub(crate) mod record;
