/*
We reconstruct the input projections consumed by instruction selection across
activation storage, address joins, aggregate results, arrival parameters, byte
concatenations and owners, established views, literal compares, native code
layouts, owned block homes, primitive locals, records, references, scalar/structural
arrays and locals, storage origins, and zeroed structurals.
*/

pub(crate) mod aggregates;
pub(crate) mod bytes;
pub(crate) mod references;
pub(crate) mod storage;

pub(crate) use aggregates::{
    aggregate_result_input, record_input, scalar_array_input, structural_array_input,
    zeroed_structural_input,
};
pub(crate) use bytes::{
    byte_concatenation_input, byte_owner_input, established_view_input, literal_compare_input,
};
pub(crate) use references::{address_join_input, arrival_parameter_input, reference_input};
pub(crate) use storage::{
    activation_storage_input, native_code_layout_input, owned_block_home_input,
    primitive_local_input, storage_origin_input, structural_local_input,
};

#[cfg(test)]
mod parameter_home_tests;
