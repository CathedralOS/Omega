// We reconstruct and validate the input projections consumed by instruction
// selection across four families: `aggregates` (records, arrays, zeroed
// structurals, aggregate results), `bytes` (byte concatenations, bounded
// owners, established views), `references` (references, address joins, arrival
// parameters), and `storage` (activation storage, native code layouts, owned
// block homes, primitive/structural locals, storage origins). Each projection
// checks legalized operations against `NativeGeometry` and fails closed with
// `None` on any layout, multiplicity, or access mismatch.

// Scope boundary: this layer only validates inputs and computes target-level
// geometry and transport plans. Register allocation, slot allocation, and
// instruction emission happen downstream in `selection::scalar_graph` and
// `selection::construction`.

// Entry-vs-dispatch parameter-home agreement tests live in `parameter_home_tests`.

pub(crate) mod aggregates;
pub(crate) mod bytes;
pub(crate) mod references;
pub(crate) mod storage;

pub(crate) use aggregates::{
    aggregate_result_input, record_input, scalar_array_input, structural_array_input,
    zeroed_structural_input,
};
pub(crate) use bytes::{byte_concatenation_input, byte_owner_input, established_view_input};
pub(crate) use references::{address_join_input, arrival_parameter_input, reference_input};
pub(crate) use storage::{
    activation_storage_input, native_code_layout_input, owned_block_home_input,
    primitive_local_input, storage_origin_input, structural_local_input,
};

#[cfg(test)]
mod parameter_home_tests;
