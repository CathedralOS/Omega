/*
We define the canonical x86-64 physical register model
(`x86_64_physical_register_model`), operation and call constraint keys, and the
validated register-constraint catalog (`x86_64_register_constraint_catalog`)
across System V AMD64, Microsoft x64, Linux system calls, scalar/aggregate
calls, packed memory operations, and privileged machine instructions.
*/

pub(super) fn operand_lane(count: u16, inputs: u16) -> Vec<RegisterOperandConstraint> {
    (0..count)
        .map(|operand| {
            let written = operand >= inputs;
            let row = RegisterOperandConstraint::allocatable(
                operand,
                if written {
                    RegisterOperandAccess::Def
                } else {
                    RegisterOperandAccess::Use
                },
                physical_model::GPR64,
            );
            if written { early_clobber(row) } else { row }
        })
        .collect()
}

pub(super) fn early_clobber(operand: RegisterOperandConstraint) -> RegisterOperandConstraint {
    RegisterOperandConstraint {
        early_clobber: true,
        ..operand
    }
}

pub fn view_of(name: &str) -> &'static RegisterView {
    physical_model::x86_64_physical_register_model_ref()
        .view_named(name)
        .unwrap_or_else(|| panic!("canonical x86-64 model declares {name}"))
}

pub fn units(name: &str) -> Vec<RegisterUnitId> {
    view_of(name).units.clone()
}

pub fn units_of(names: &[&str]) -> Vec<RegisterUnitId> {
    sorted_units(
        names
            .iter()
            .flat_map(|name| view_of(name).units.iter().copied()),
    )
}

pub fn ymm_high_units() -> Vec<RegisterUnitId> {
    sorted_units((0..16).map(|index| {
        let name = format!("ymm{index}");
        view_of(&name).units[1]
    }))
}

use register_model::{
    RegisterOperandAccess, RegisterOperandConstraint, RegisterUnitId, RegisterView, sorted_units,
};

#[path = "calling/call_keys.rs"]
mod call_keys;
mod constraint_catalog;
#[path = "calling/float_scalar_calls/float_scalar_calls.rs"]
mod float_scalar_calls;
#[cfg(test)]
#[path = "calling/float_transport_tests.rs"]
mod float_transport_tests;
#[path = "calling/indirect_results.rs"]
mod indirect_results;
#[path = "calling/mixed_aggregate_calls/mixed_aggregate_calls.rs"]
mod mixed_aggregate_calls;
#[path = "calling/mixed_calls.rs"]
mod mixed_calls;
mod operation_keys;
mod packed_memory;
mod physical_model;
#[path = "calling/system_calls/system_calls.rs"]
mod system_calls;
pub use system_calls::x86_64_linux_system_call_keys;
#[cfg(test)]
mod tests;
pub use call_keys::X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64;
pub use call_keys::{
    X86_64_MICROSOFT_CALL, X86_64_MICROSOFT_CALL_UNIT, X86_64_MICROSOFT_RETURN,
    X86_64_MICROSOFT_RETURN_UNIT, X86_64_SYSTEM_V_CALL, X86_64_SYSTEM_V_RETURN,
    X86_64_SYSTEM_V_RETURN_UNIT, x86_64_microsoft_aggregate_call_keys,
    x86_64_microsoft_aggregate_return_keys, x86_64_microsoft_normalized_foreign_call_keys,
    x86_64_microsoft_register_call_keys, x86_64_microsoft_register_unit_call_keys,
    x86_64_preservation_convention_for_target, x86_64_system_v_aggregate_call_keys,
    x86_64_system_v_aggregate_return_keys, x86_64_system_v_normalized_foreign_call_keys,
    x86_64_system_v_register_call_keys, x86_64_system_v_register_unit_call_keys,
};
pub use constraint_catalog::x86_64_register_constraint_catalog_for;
pub use constraint_catalog::{
    X86_64RegisterConstraintCatalogValidationError, prepare_x86_64_register_constraint_catalog,
    validate_x86_64_register_constraint_catalog, x86_64_register_constraint_catalog,
};
pub use float_scalar_calls::{x86_64_float_scalar_call_keys, x86_64_float_scalar_return_keys};
pub use indirect_results::x86_64_indirect_aggregate_call_keys;
pub use mixed_aggregate_calls::{
    x86_64_microsoft_mixed_aggregate_call_keys, x86_64_system_v_mixed_aggregate_call_keys,
};
pub use mixed_calls::{
    x86_64_microsoft_mixed_unit_call_keys, x86_64_system_v_mixed_unit_call_keys,
};
pub use operation_keys::X86_64_EXTEND_INTEGER_WORD;
pub use operation_keys::{
    X86_64_ACCESSOR_READ, X86_64_ACCESSOR_WRITE, X86_64_ADD_I64, X86_64_ADD_I64_IMMEDIATE,
    X86_64_ADDRESS_OFFSET, X86_64_ATOMIC_BITWISE_UPDATE, X86_64_ATOMIC_COMPARE_EXCHANGE,
    X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE, X86_64_ATOMIC_FENCE, X86_64_ATOMIC_LOAD,
    X86_64_ATOMIC_STORE, X86_64_ATOMIC_UPDATE, X86_64_BITS_TO_FLOAT32, X86_64_BITS_TO_FLOAT64,
    X86_64_BYTE_LITERAL_IMAGE_ADDRESS, X86_64_CODE_SEGMENT_RELOAD, X86_64_COMPARE_BYTE_SEQUENCES,
    X86_64_COMPARE_I64, X86_64_COMPARE_I64_IMMEDIATE, X86_64_COMPARE_I64_ZERO,
    X86_64_CONDITIONAL_BRANCH, X86_64_CONTROL_REGISTER_READ, X86_64_CONTROL_REGISTER_WRITE,
    X86_64_COPY_BYTES, X86_64_COPY_I64, X86_64_CRASH, X86_64_DATA_SEGMENT_RELOAD,
    X86_64_DIVIDE_I64, X86_64_DIVIDE_U64, X86_64_FLAGS_RESTORE, X86_64_FLAGS_SNAPSHOT,
    X86_64_FLOAT_RESULT_SATURATING, X86_64_FLOAT_RESULT_TRAPPING, X86_64_FLOAT32_TO_BITS,
    X86_64_FLOAT64_TO_BITS, X86_64_FRAME_ADDRESS, X86_64_GLOBAL_DESCRIPTOR_TABLE,
    X86_64_HOSTED_EXIT_PROCESS_I32, X86_64_HOSTED_READ_BYTE, X86_64_HOSTED_WRITE_BYTE_I32,
    X86_64_IEEE_FLOAT_ARITHMETIC, X86_64_IEEE_FLOAT_CONVERSION_CONTROL,
    X86_64_IEEE_FLOAT_DIRECTED_BINARY, X86_64_IEEE_FLOAT_DIRECTED_UNARY, X86_64_IEEE_FLOAT_TERNARY,
    X86_64_IEEE_FLOAT_UNARY, X86_64_INSTALLED_INTERRUPT_CPU_CHECK,
    X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION, X86_64_INSTALLED_INTERRUPT_TASK_COMMIT,
    X86_64_INTERRUPT_CONTROL, X86_64_JUMP, X86_64_LOAD_ENCODED_SCALAR, X86_64_LOAD8,
    X86_64_LOAD8_INDEXED, X86_64_LOAD16, X86_64_LOAD32, X86_64_LOAD64, X86_64_MATERIALIZE_BOOLEAN,
    X86_64_MATERIALIZE_I64, X86_64_MEMORY_FENCE, X86_64_MODEL_SPECIFIC_READ,
    X86_64_MODEL_SPECIFIC_WRITE, X86_64_MULTIPLY_I64, X86_64_PACKED_ABS_DIFF_I16X8,
    X86_64_PACKED_ABS_DIFF_I16X8_REG, X86_64_PACKED_ABS_I16X8, X86_64_PACKED_ABS_I16X8_REG,
    X86_64_PACKED_ADD_F32X4, X86_64_PACKED_ADD_F32X4_REG, X86_64_PACKED_ADD_I16X8,
    X86_64_SCALAR_FLOAT_BINARY_REG, X86_64_SCALAR_FLOAT_COMPARE_REG, X86_64_SCALAR_FLOAT_UNARY_REG,
    X86_64_VZEROUPPER, X86_64_PACKED_LOAD_256, X86_64_PACKED_STORE_256, X86_64_PACKED_COPY_256_REG,
    X86_64_PACKED_SPLAT_F32X8_REG, X86_64_PACKED_ADD_F32X8_REG, X86_64_PACKED_SUB_F32X8_REG,
    X86_64_PACKED_MUL_F32X8_REG, X86_64_PACKED_FMA_F32X8_REG, X86_64_PACKED_HSUM_F32X8_TO_F32_REG,
    X86_64_PACKED_ADD_I16X8_REG, X86_64_PACKED_ADD_U8X16, X86_64_PACKED_ADD_U8X16_REG,
    X86_64_PACKED_ADD_U32X4, X86_64_PACKED_ADD_U32X4_REG, X86_64_PACKED_BIT_AND_I16X8,
    X86_64_PACKED_BIT_AND_I16X8_REG, X86_64_PACKED_BIT_AND_U8X16, X86_64_PACKED_BIT_AND_U8X16_REG,
    X86_64_PACKED_BIT_AND_U32X4, X86_64_PACKED_BIT_AND_U32X4_REG, X86_64_PACKED_BIT_ANDNOT_I16X8,
    X86_64_PACKED_BIT_ANDNOT_I16X8_REG, X86_64_PACKED_BIT_ANDNOT_U32X4,
    X86_64_PACKED_BIT_ANDNOT_U32X4_REG, X86_64_PACKED_BIT_OR_U8X16, X86_64_PACKED_BIT_OR_U8X16_REG,
    X86_64_PACKED_BIT_OR_U32X4, X86_64_PACKED_BIT_OR_U32X4_REG, X86_64_PACKED_BIT_XOR_U32X4,
    X86_64_PACKED_BIT_XOR_U32X4_REG, X86_64_PACKED_BIT_XOR_U64X2, X86_64_PACKED_BIT_XOR_U64X2_REG,
    X86_64_PACKED_CLMUL_STEP_U64X2, X86_64_PACKED_CLMUL_STEP_U64X2_REG, X86_64_PACKED_CMPEQ_U8X16,
    X86_64_PACKED_CMPEQ_U8X16_REG, X86_64_PACKED_CMPGT_I8X16, X86_64_PACKED_CMPGT_I8X16_REG,
    X86_64_PACKED_CMPGT_I16X8, X86_64_PACKED_CMPGT_I16X8_REG, X86_64_PACKED_COPY_128_REG,
    X86_64_PACKED_DOT1_F32X8, X86_64_PACKED_DOT1_F32X64, X86_64_PACKED_DOT4_F32X1024X2048,
    X86_64_PACKED_STEPUP_F32X64, X86_64_PACKED_SINCDOT2_F32X8,
    X86_64_PACKED_FMA_F32X4, X86_64_PACKED_FMA_F32X4_REG, X86_64_PACKED_FROM_GPR64_PAIR,
    X86_64_PACKED_FROM_GPR64_ZERO_EXTEND, X86_64_PACKED_LOAD_32_ZERO_EXTEND,
    X86_64_PACKED_LOAD_64_ZERO_EXTEND, X86_64_PACKED_LOAD_128,
    X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND, X86_64_PACKED_MATERIALIZE_ZERO, X86_64_PACKED_MIN_I16X8,
    X86_64_PACKED_MIN_I16X8_REG, X86_64_PACKED_MOVEMASK_U8X16, X86_64_PACKED_MUL_F32X4,
    X86_64_PACKED_MUL_F32X4_REG, X86_64_PACKED_MUL_I16X8, X86_64_PACKED_MUL_I16X8_REG,
    X86_64_PACKED_MUL_I32X4, X86_64_PACKED_MUL_I32X4_REG,
    X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4, X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_SHIFT_LEFT_U32X4, X86_64_PACKED_SHIFT_LEFT_U32X4_REG,
    X86_64_PACKED_SHIFT_RIGHT_I16X8, X86_64_PACKED_SHIFT_RIGHT_I16X8_REG,
    X86_64_PACKED_SHIFT_RIGHT_I32X4, X86_64_PACKED_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
    X86_64_PACKED_SHUFFLE_GENERAL_I16X8, X86_64_PACKED_SHUFFLE_I16X8,
    X86_64_PACKED_SHUFFLE_I16X8_REG, X86_64_PACKED_STORE_32, X86_64_PACKED_STORE_64,
    X86_64_PACKED_STORE_128, X86_64_PACKED_SUB_F32X4, X86_64_PACKED_SUB_F32X4_REG,
    X86_64_PACKED_SUB_I16X8, X86_64_PACKED_SUB_I16X8_REG, X86_64_PACKED_SUB_I32X4,
    X86_64_PACKED_SUB_I32X4_REG, X86_64_PACKED_TBL_U8X16, X86_64_PACKED_TBL_U8X16_REG,
    X86_64_PACKED_UDOT_U8X16_TO_U32X4, X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
    X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8, X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
    X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4, X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_I16X4_TO_I32X4, X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4, X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_U8X4_TO_I16X8, X86_64_PACKED_WIDEN_U8X8_TO_I16X8,
    X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG, X86_64_PORT_REGISTER_READ, X86_64_PORT_REGISTER_WRITE,
    X86_64_PORT_WRITE, X86_64_PRIVILEGED_CRASH, X86_64_PROCESSOR_HALT, X86_64_REMAINDER_I64,
    X86_64_REMAINDER_U64, X86_64_RESTORE_FLOATING_CONTROL, X86_64_SATURATING_ADD_CLAMPED,
    X86_64_SATURATING_ADD_U64, X86_64_SATURATING_DIVIDE_SIGNED, X86_64_SATURATING_MULTIPLY_CLAMPED,
    X86_64_SATURATING_MULTIPLY_U64, X86_64_SATURATING_SUBTRACT_CLAMPED,
    X86_64_SATURATING_SUBTRACT_UNSIGNED, X86_64_SAVE_FLOATING_CONTROL, X86_64_SCALED_INDEXED_LOAD,
    X86_64_SCAN_BYTE_SEQUENCE, X86_64_SEGMENT_SELECTOR_READ, X86_64_SHIFT_I64, X86_64_STORE,
    X86_64_STORE_ENCODED_SCALAR, X86_64_STORE64, X86_64_SUBTRACT_I64,
    X86_64_SUBTRACT_I64_IMMEDIATE, X86_64_TASK_REGISTER_ACTIVATE, X86_64_TASK_REGISTER_READ,
    X86_64_TRAPPING_BINARY, X86_64_TRAPPING_CONVERT, X86_64_TRAPPING_FIXED_PAIR,
    X86_64_TRAPPING_SHIFT, X86_64_ZERO_BYTES,
};
pub use operation_keys::{
    X86_64_INLINE_ASSEMBLY_DEFAULT, X86_64_LINUX_SYSTEM_CALL, x86_64_required_register_constraints,
};
pub use packed_memory::{X86_64_LOAD_PACKED, X86_64_STORE_PACKED};
pub use physical_model::{
    canonical_x86_64_physical_register_model_identity, x86_64_physical_register_model_ref,
};
pub use physical_model::{
    validated_x86_64_physical_register_model, x86_64_fixed_register_view,
    x86_64_physical_register_model,
};
