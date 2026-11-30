/*
We define the canonical AArch64 physical register model
(`aarch64_physical_register_model`), operation and call constraint keys, and the
validated register-constraint catalog (`aarch64_register_constraint_catalog`)
across AAPCS64, Darwin, Linux system calls, scalar/aggregate calls, and
floating-point transport.
*/

mod call_keys;
mod constraint_catalog;
mod float_scalar_calls;
#[cfg(test)]
mod float_transport_tests;
mod indirect_results;
mod mixed_calls;
mod operation_keys;
mod physical_model;
mod system_calls;
pub use system_calls::aarch64_linux_system_call_keys;
#[cfg(test)]
mod tests;
pub use call_keys::AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64;
pub use call_keys::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT, AARCH64_DARWIN_CALL,
    AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT,
    aarch64_aapcs64_normalized_foreign_call_keys, aarch64_aapcs64_register_call_keys,
    aarch64_aapcs64_register_unit_call_keys, aarch64_darwin_normalized_foreign_call_keys,
    aarch64_darwin_register_call_keys, aarch64_darwin_register_unit_call_keys,
    aarch64_preservation_convention_for_target, aarch64_register_aggregate_call_keys,
    aarch64_register_aggregate_return_keys, aarch64_register_unit_call_keys,
};
pub use constraint_catalog::aarch64_register_constraint_catalog_for;
pub use constraint_catalog::{
    Aarch64RegisterConstraintCatalogValidationError, aarch64_register_constraint_catalog,
    prepare_aarch64_register_constraint_catalog, validate_aarch64_register_constraint_catalog,
};
pub use float_scalar_calls::{aarch64_float_scalar_call_keys, aarch64_float_scalar_return_keys};
pub use indirect_results::aarch64_indirect_aggregate_call_keys;
pub use mixed_calls::{
    aarch64_aapcs64_mixed_unit_call_keys, aarch64_darwin_mixed_unit_call_keys,
    aarch64_mixed_aggregate_call_keys, aarch64_mixed_unit_call_keys,
};
pub use operation_keys::AARCH64_EXTEND_INTEGER_WORD;
pub use operation_keys::{
    AARCH64_ACCESSOR_READ, AARCH64_ACCESSOR_WRITE, AARCH64_ADD_I64, AARCH64_ADD_I64_IMMEDIATE,
    AARCH64_ADDRESS_OFFSET, AARCH64_ATOMIC_COMPARE_EXCHANGE, AARCH64_ATOMIC_COMPARE_EXCHANGE_ONCE,
    AARCH64_ATOMIC_FENCE, AARCH64_ATOMIC_LOAD, AARCH64_ATOMIC_STORE, AARCH64_ATOMIC_UPDATE,
    AARCH64_BITS_TO_FLOAT32, AARCH64_BITS_TO_FLOAT64, AARCH64_BYTE_LITERAL_IMAGE_ADDRESS,
    AARCH64_COMPARE_BYTE_SEQUENCES, AARCH64_COMPARE_I64, AARCH64_COMPARE_I64_IMMEDIATE,
    AARCH64_COMPARE_I64_ZERO, AARCH64_CONDITIONAL_BRANCH, AARCH64_COPY_BYTES, AARCH64_COPY_I64,
    AARCH64_CRASH, AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32, AARCH64_DARWIN_HOSTED_READ_BYTE,
    AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32, AARCH64_DIVIDE_I64, AARCH64_DIVIDE_U64,
    AARCH64_FLOAT_RESULT_SATURATING, AARCH64_FLOAT_RESULT_TRAPPING, AARCH64_FLOAT32_TO_BITS,
    AARCH64_FLOAT64_TO_BITS, AARCH64_FRAME_ADDRESS, AARCH64_HOSTED_EXIT_PROCESS_I32,
    AARCH64_HOSTED_READ_BYTE, AARCH64_HOSTED_WRITE_BYTE_I32, AARCH64_IEEE_FLOAT_ARITHMETIC,
    AARCH64_IEEE_FLOAT_TERNARY, AARCH64_IEEE_FLOAT_UNARY, AARCH64_JUMP,
    AARCH64_LOAD_ENCODED_SCALAR, AARCH64_LOAD_PACKED, AARCH64_LOAD8, AARCH64_LOAD8_INDEXED,
    AARCH64_LOAD16, AARCH64_LOAD32, AARCH64_LOAD64, AARCH64_MATERIALIZE_BOOLEAN,
    AARCH64_MATERIALIZE_I64, AARCH64_MEMORY_FENCE, AARCH64_MULTIPLY_I64, AARCH64_PACKED_ABS_I16X8,
    AARCH64_PACKED_ADD_I16X8, AARCH64_PACKED_ADD_U8X16, AARCH64_PACKED_BIT_AND_I16X8,
    AARCH64_PACKED_BIT_ANDNOT_I16X8, AARCH64_PACKED_CMPGT_I16X8,
    AARCH64_PACKED_LOAD_I16X4_ZERO_EXTEND, AARCH64_PACKED_MIN_I16X8,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    AARCH64_PACKED_SHIFT_RIGHT_I16X8, AARCH64_PACKED_SUB_I16X8, AARCH64_PACKED_WIDEN_U8X4_TO_I16X8,
    AARCH64_PACKED_WIDEN_U8X8_TO_I16X8, AARCH64_REMAINDER_I64, AARCH64_REMAINDER_U64,
    AARCH64_RESTORE_FLOATING_CONTROL, AARCH64_SATURATING_ADD_CLAMPED, AARCH64_SATURATING_ADD_U64,
    AARCH64_SATURATING_DIVIDE_SIGNED, AARCH64_SATURATING_MULTIPLY_CLAMPED,
    AARCH64_SATURATING_MULTIPLY_U64, AARCH64_SATURATING_SUBTRACT_CLAMPED,
    AARCH64_SATURATING_SUBTRACT_UNSIGNED, AARCH64_SAVE_FLOATING_CONTROL,
    AARCH64_SCALED_INDEXED_LOAD, AARCH64_SCAN_BYTE_SEQUENCE, AARCH64_SHIFT_I64, AARCH64_STORE,
    AARCH64_STORE_ENCODED_SCALAR, AARCH64_STORE_PACKED, AARCH64_STORE64, AARCH64_SUBTRACT_I64,
    AARCH64_SUBTRACT_I64_IMMEDIATE, AARCH64_SYSTEM_REGISTER_READ, AARCH64_SYSTEM_REGISTER_WRITE,
    AARCH64_TRAPPING_BINARY, AARCH64_TRAPPING_CONVERT, AARCH64_TRAPPING_FIXED_PAIR,
    AARCH64_TRAPPING_SHIFT, AARCH64_ZERO_BYTES,
};
pub use operation_keys::{
    AARCH64_INLINE_ASSEMBLY_DEFAULT, AARCH64_LINUX_SYSTEM_CALL,
    AARCH64_REQUIRED_REGISTER_CONSTRAINTS,
};
pub use physical_model::{
    aarch64_fixed_register_view, aarch64_physical_register_model,
    validated_aarch64_physical_register_model,
};
pub use physical_model::{
    aarch64_physical_register_model_ref, canonical_aarch64_physical_register_model_identity,
};
