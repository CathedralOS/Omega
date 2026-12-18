//! Input projections for activation claims, locals, code layouts, and storage origins.

// This module validates storage-oriented inputs for instruction selection:
// activation-claim stack footprints (`activation_storage_input`), native
// code-layout descriptors (`native_code_layout_input`), owned block-parameter
// store destinations (`owned_block_home_input`), primitive locals and
// scalar/length read geometry (`primitive_local_input`), memory/scalar backing
// origin graphs (`storage_origin_input`), and vacant structural locals
// (`structural_local_input`).

// Scope boundary: these modules validate layouts, codecs, and backing-storage
// provenance; stack frame allocation and memory load/store emission happen
// downstream in `scalar_graph`.

pub(crate) mod activation_storage_input;
pub(crate) mod native_code_layout_input;
pub(crate) mod owned_block_home_input;
pub(crate) mod primitive_local_input;
pub(crate) mod storage_origin_input;
pub(crate) mod structural_local_input;
