/*
We reconstruct the input projections consumed by instruction selection across
activation storage, address joins, aggregate results, arrival parameters, byte
concatenations and owners, established views, literal compares, native code
layouts, owned block homes, primitive locals, records, references, scalar/structural
arrays and locals, storage origins, and zeroed structurals.
*/

pub(crate) mod activation_storage_input;

pub(crate) mod address_join_input;

pub(crate) mod aggregate_result_input;

pub(crate) mod arrival_parameter_input;

pub(crate) mod byte_concatenation_input;

pub(crate) mod byte_owner_input;

pub(crate) mod established_view_input;

pub(crate) mod literal_compare_input;

pub(crate) mod native_code_layout_input;

pub(crate) mod owned_block_home_input;

pub(crate) mod primitive_local_input;

pub(crate) mod record_input;

pub(crate) mod reference_input;

pub(crate) mod scalar_array_input;

pub(crate) mod storage_origin_input;

pub(crate) mod structural_array_input;

pub(crate) mod structural_local_input;

pub(crate) mod zeroed_structural_input;

#[cfg(test)]
mod parameter_home_tests;
