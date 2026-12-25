// Assembles, caches, and validates the canonical AArch64 register-constraint
// catalog across scalar, SIMD, atomic, floating-point, syscall, and call rows.

use crate::register_model::physical_model::{FLOAT64, GPR64, VECTOR128};
use crate::register_model::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT, AARCH64_ADD_I64,
    AARCH64_ADD_I64_IMMEDIATE, AARCH64_ADDRESS_OFFSET, AARCH64_BITS_TO_FLOAT32,
    AARCH64_BITS_TO_FLOAT64, AARCH64_BYTE_LITERAL_IMAGE_ADDRESS, AARCH64_COMPARE_BYTE_SEQUENCES,
    AARCH64_COMPARE_I64, AARCH64_COMPARE_I64_IMMEDIATE, AARCH64_COMPARE_I64_ZERO,
    AARCH64_CONDITIONAL_BRANCH, AARCH64_COPY_BYTES, AARCH64_COPY_FLOAT64, AARCH64_COPY_I64,
    AARCH64_DARWIN_CALL, AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32,
    AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32, AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT,
    AARCH64_DIVIDE_I64, AARCH64_DIVIDE_U64, AARCH64_FLOAT32_TO_BITS, AARCH64_FLOAT64_TO_BITS,
    AARCH64_FLOAT64_TO_VECTOR128, AARCH64_FRAME_ADDRESS, AARCH64_HOSTED_EXIT_PROCESS_I32,
    AARCH64_HOSTED_WRITE_BYTE_I32, AARCH64_INLINE_ASSEMBLY_DEFAULT, AARCH64_JUMP,
    AARCH64_LINUX_SYSTEM_CALL, AARCH64_LOAD_ENCODED_SCALAR, AARCH64_LOAD_INDEXED,
    AARCH64_LOAD_PACKED, AARCH64_LOAD8, AARCH64_LOAD8_INDEXED, AARCH64_LOAD16, AARCH64_LOAD32,
    AARCH64_LOAD64, AARCH64_LOAD64_PAIR, AARCH64_MATERIALIZE_BOOLEAN, AARCH64_MATERIALIZE_I64,
    AARCH64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE, AARCH64_MULTIPLY_I64,
    AARCH64_PACKED_ABS_DIFF_I16X8, AARCH64_PACKED_ABS_DIFF_I16X8_REG, AARCH64_PACKED_ABS_I8X16,
    AARCH64_PACKED_ABS_I8X16_REG, AARCH64_PACKED_ABS_I16X8, AARCH64_PACKED_ABS_I16X8_REG,
    AARCH64_PACKED_ABS_I32X4, AARCH64_PACKED_ABS_I32X4_REG, AARCH64_PACKED_ADD_F32X4,
    AARCH64_PACKED_ADD_F32X4_REG, AARCH64_PACKED_ADD_F64X2, AARCH64_PACKED_ADD_F64X2_REG,
    AARCH64_PACKED_ADD_I16X8, AARCH64_PACKED_ADD_I16X8_REG, AARCH64_PACKED_ADD_U8X16,
    AARCH64_PACKED_ADD_U8X16_REG, AARCH64_PACKED_ADD_U32X4, AARCH64_PACKED_ADD_U32X4_REG,
    AARCH64_PACKED_ADD_U64X2, AARCH64_PACKED_ADD_U64X2_REG, AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16,
    AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG, AARCH64_PACKED_AVG_U8X16,
    AARCH64_PACKED_AVG_U8X16_REG, AARCH64_PACKED_AVG_U16X8, AARCH64_PACKED_AVG_U16X8_REG,
    AARCH64_PACKED_BIT_AND_I16X8, AARCH64_PACKED_BIT_AND_I16X8_REG, AARCH64_PACKED_BIT_AND_U8X16,
    AARCH64_PACKED_BIT_AND_U8X16_REG, AARCH64_PACKED_BIT_AND_U32X4,
    AARCH64_PACKED_BIT_AND_U32X4_REG, AARCH64_PACKED_BIT_ANDNOT_I16X8,
    AARCH64_PACKED_BIT_ANDNOT_I16X8_REG, AARCH64_PACKED_BIT_ANDNOT_U32X4,
    AARCH64_PACKED_BIT_ANDNOT_U32X4_REG, AARCH64_PACKED_BIT_OR_U8X16,
    AARCH64_PACKED_BIT_OR_U8X16_REG, AARCH64_PACKED_BIT_OR_U32X4, AARCH64_PACKED_BIT_OR_U32X4_REG,
    AARCH64_PACKED_BIT_SELECT_F32X4, AARCH64_PACKED_BIT_SELECT_F32X4_REG,
    AARCH64_PACKED_BIT_SELECT_I16X8_REG, AARCH64_PACKED_BIT_XOR_U32X4,
    AARCH64_PACKED_BIT_XOR_U32X4_REG, AARCH64_PACKED_BIT_XOR_U64X2,
    AARCH64_PACKED_BIT_XOR_U64X2_REG, AARCH64_PACKED_BROADCAST_GPR,
    AARCH64_PACKED_CLMUL_STEP_U64X2, AARCH64_PACKED_CLMUL_STEP_U64X2_REG,
    AARCH64_PACKED_CLMUL_XOR_U64X2_REG, AARCH64_PACKED_CMPEQ_F32X4, AARCH64_PACKED_CMPEQ_F32X4_REG,
    AARCH64_PACKED_CMPEQ_F64X2, AARCH64_PACKED_CMPEQ_F64X2_REG, AARCH64_PACKED_CMPEQ_I16X8,
    AARCH64_PACKED_CMPEQ_I16X8_REG, AARCH64_PACKED_CMPEQ_U8X16, AARCH64_PACKED_CMPEQ_U8X16_REG,
    AARCH64_PACKED_CMPEQ_U32X4, AARCH64_PACKED_CMPEQ_U32X4_REG, AARCH64_PACKED_CMPEQ_U64X2,
    AARCH64_PACKED_CMPEQ_U64X2_REG, AARCH64_PACKED_CMPGT_I8X16, AARCH64_PACKED_CMPGT_I8X16_REG,
    AARCH64_PACKED_CMPGT_I16X8, AARCH64_PACKED_CMPGT_I16X8_REG, AARCH64_PACKED_CMPGT_I32X4,
    AARCH64_PACKED_CMPGT_I32X4_REG, AARCH64_PACKED_CMPGT_I64X2, AARCH64_PACKED_CMPGT_I64X2_REG,
    AARCH64_PACKED_CMPLE_F32X4, AARCH64_PACKED_CMPLE_F32X4_REG, AARCH64_PACKED_CMPLE_F64X2,
    AARCH64_PACKED_CMPLE_F64X2_REG, AARCH64_PACKED_CMPLT_F32X4, AARCH64_PACKED_CMPLT_F32X4_REG,
    AARCH64_PACKED_CMPLT_F64X2, AARCH64_PACKED_CMPLT_F64X2_REG, AARCH64_PACKED_CONCAT_U8X8,
    AARCH64_PACKED_CONCAT_U8X8_REG, AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
    AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG, AARCH64_PACKED_CONVERT_I32X4_TO_F32X4,
    AARCH64_PACKED_CONVERT_I32X4_TO_F32X4_REG, AARCH64_PACKED_COPY_128_REG,
    AARCH64_PACKED_DEINTERLEAVE3_U8X16, AARCH64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
    AARCH64_PACKED_DEINTERLEAVE4_U8X16, AARCH64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
    AARCH64_PACKED_DIV_F32X4, AARCH64_PACKED_DIV_F32X4_REG, AARCH64_PACKED_DIV_F64X2,
    AARCH64_PACKED_DIV_F64X2_REG, AARCH64_PACKED_FMA_F32X4, AARCH64_PACKED_FMA_F32X4_REG,
    AARCH64_PACKED_FMA_F64X2, AARCH64_PACKED_FMA_F64X2_REG, AARCH64_PACKED_FROM_GPR64_PAIR,
    AARCH64_PACKED_FROM_GPR64_ZERO_EXTEND, AARCH64_PACKED_HIGH_TO_GPR64,
    AARCH64_PACKED_INTERLEAVE3_U8X16, AARCH64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
    AARCH64_PACKED_INTERLEAVE4_U8X8, AARCH64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    AARCH64_PACKED_INTERLEAVE4_U8X16, AARCH64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
    AARCH64_PACKED_LOAD_32_ZERO_EXTEND, AARCH64_PACKED_LOAD_64_ZERO_EXTEND,
    AARCH64_PACKED_LOAD_128, AARCH64_PACKED_LOAD_I16X4_ZERO_EXTEND, AARCH64_PACKED_LOAD32_INDEXED,
    AARCH64_PACKED_LOAD128_PAIR, AARCH64_PACKED_MATERIALIZE_ZERO, AARCH64_PACKED_MAX_F32X4,
    AARCH64_PACKED_MAX_F32X4_REG, AARCH64_PACKED_MAX_F64X2, AARCH64_PACKED_MAX_F64X2_REG,
    AARCH64_PACKED_MAX_I8X16, AARCH64_PACKED_MAX_I8X16_REG, AARCH64_PACKED_MAX_I16X8,
    AARCH64_PACKED_MAX_I16X8_REG, AARCH64_PACKED_MAX_I32X4, AARCH64_PACKED_MAX_I32X4_REG,
    AARCH64_PACKED_MAX_U8X16, AARCH64_PACKED_MAX_U8X16_REG, AARCH64_PACKED_MAX_U16X8,
    AARCH64_PACKED_MAX_U16X8_REG, AARCH64_PACKED_MAX_U32X4, AARCH64_PACKED_MAX_U32X4_REG,
    AARCH64_PACKED_MIN_F32X4, AARCH64_PACKED_MIN_F32X4_REG, AARCH64_PACKED_MIN_F64X2,
    AARCH64_PACKED_MIN_F64X2_REG, AARCH64_PACKED_MIN_I8X16, AARCH64_PACKED_MIN_I8X16_REG,
    AARCH64_PACKED_MIN_I16X8, AARCH64_PACKED_MIN_I16X8_REG, AARCH64_PACKED_MIN_I32X4,
    AARCH64_PACKED_MIN_I32X4_REG, AARCH64_PACKED_MIN_U8X16, AARCH64_PACKED_MIN_U8X16_REG,
    AARCH64_PACKED_MIN_U16X8, AARCH64_PACKED_MIN_U16X8_REG, AARCH64_PACKED_MIN_U32X4,
    AARCH64_PACKED_MIN_U32X4_REG, AARCH64_PACKED_MOVEMASK_U8X16, AARCH64_PACKED_MOVEMASK_U8X16_REG,
    AARCH64_PACKED_MOVEMASK_U32X4, AARCH64_PACKED_MOVEMASK_U32X4_REG,
    AARCH64_PACKED_MOVEMASK_U64X2, AARCH64_PACKED_MOVEMASK_U64X2_REG,
    AARCH64_PACKED_MUL_ADD_I16X8_REG, AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4,
    AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG, AARCH64_PACKED_MUL_F32X4,
    AARCH64_PACKED_MUL_F32X4_REG, AARCH64_PACKED_MUL_F64X2, AARCH64_PACKED_MUL_F64X2_REG,
    AARCH64_PACKED_MUL_HIGH_I16X8, AARCH64_PACKED_MUL_HIGH_I16X8_REG,
    AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8, AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    AARCH64_PACKED_MUL_HIGH_U16X8, AARCH64_PACKED_MUL_HIGH_U16X8_REG, AARCH64_PACKED_MUL_I16X8,
    AARCH64_PACKED_MUL_I16X8_REG, AARCH64_PACKED_MUL_I32X4, AARCH64_PACKED_MUL_I32X4_REG,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG, AARCH64_PACKED_NEG_F32X4,
    AARCH64_PACKED_NEG_F32X4_REG, AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
    AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
    AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4, AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    AARCH64_PACKED_SATURATING_ADD_I8X16, AARCH64_PACKED_SATURATING_ADD_I8X16_REG,
    AARCH64_PACKED_SATURATING_ADD_I16X8, AARCH64_PACKED_SATURATING_ADD_I16X8_REG,
    AARCH64_PACKED_SATURATING_ADD_U8X16, AARCH64_PACKED_SATURATING_ADD_U8X16_REG,
    AARCH64_PACKED_SATURATING_ADD_U16X8, AARCH64_PACKED_SATURATING_ADD_U16X8_REG,
    AARCH64_PACKED_SATURATING_SUB_I8X16, AARCH64_PACKED_SATURATING_SUB_I8X16_REG,
    AARCH64_PACKED_SATURATING_SUB_I16X8, AARCH64_PACKED_SATURATING_SUB_I16X8_REG,
    AARCH64_PACKED_SATURATING_SUB_U8X16, AARCH64_PACKED_SATURATING_SUB_U8X16_REG,
    AARCH64_PACKED_SATURATING_SUB_U16X8, AARCH64_PACKED_SATURATING_SUB_U16X8_REG,
    AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16, AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
    AARCH64_PACKED_SHIFT_LEFT_I16X8, AARCH64_PACKED_SHIFT_LEFT_I16X8_REG,
    AARCH64_PACKED_SHIFT_LEFT_U32X4, AARCH64_PACKED_SHIFT_LEFT_U32X4_REG,
    AARCH64_PACKED_SHIFT_LEFT_U64X2, AARCH64_PACKED_SHIFT_LEFT_U64X2_REG,
    AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16, AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
    AARCH64_PACKED_SHIFT_RIGHT_I16X8, AARCH64_PACKED_SHIFT_RIGHT_I16X8_REG,
    AARCH64_PACKED_SHIFT_RIGHT_I32X4, AARCH64_PACKED_SHIFT_RIGHT_I32X4_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8, AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4, AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2, AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
    AARCH64_PACKED_SHUFFLE_GENERAL_I16X8, AARCH64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
    AARCH64_PACKED_SHUFFLE_I16X8, AARCH64_PACKED_SHUFFLE_I16X8_REG, AARCH64_PACKED_SHUFFLE_U32X4,
    AARCH64_PACKED_SHUFFLE_U32X4_REG, AARCH64_PACKED_SQRT_F32X4, AARCH64_PACKED_SQRT_F32X4_REG,
    AARCH64_PACKED_SQRT_F64X2, AARCH64_PACKED_SQRT_F64X2_REG, AARCH64_PACKED_STORE_32,
    AARCH64_PACKED_STORE_64, AARCH64_PACKED_STORE_128, AARCH64_PACKED_STORE_128_STREAMING,
    AARCH64_PACKED_STORE32_INDEXED, AARCH64_PACKED_STORE128_PAIR, AARCH64_PACKED_SUB_F32X4,
    AARCH64_PACKED_SUB_F32X4_REG, AARCH64_PACKED_SUB_F64X2, AARCH64_PACKED_SUB_F64X2_REG,
    AARCH64_PACKED_SUB_I16X8, AARCH64_PACKED_SUB_I16X8_REG, AARCH64_PACKED_SUB_I32X4,
    AARCH64_PACKED_SUB_I32X4_REG, AARCH64_PACKED_SUB_U8X16, AARCH64_PACKED_SUB_U8X16_REG,
    AARCH64_PACKED_SUB_U64X2, AARCH64_PACKED_SUB_U64X2_REG, AARCH64_PACKED_TABLE_LOOKUP_2_U8X16,
    AARCH64_PACKED_TABLE_LOOKUP_2_U8X16_REG, AARCH64_PACKED_TBL_U8X16,
    AARCH64_PACKED_TBL_U8X16_REG, AARCH64_PACKED_TO_GPR64, AARCH64_PACKED_UDOT_U8X16_TO_U32X4,
    AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG, AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
    AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG, AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
    AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG, AARCH64_PACKED_WIDEN_I16X4_TO_I32X4,
    AARCH64_PACKED_WIDEN_I16X4_TO_I32X4_REG, AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
    AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG, AARCH64_PACKED_WIDEN_U8X4_TO_I16X8,
    AARCH64_PACKED_WIDEN_U8X8_TO_I16X8, AARCH64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
    AARCH64_REMAINDER_I64, AARCH64_REMAINDER_U64, AARCH64_REQUIRED_REGISTER_CONSTRAINTS,
    AARCH64_SATURATING_ADD_CLAMPED, AARCH64_SATURATING_ADD_U64, AARCH64_SATURATING_DIVIDE_SIGNED,
    AARCH64_SATURATING_MULTIPLY_CLAMPED, AARCH64_SATURATING_MULTIPLY_U64,
    AARCH64_SATURATING_SUBTRACT_CLAMPED, AARCH64_SATURATING_SUBTRACT_UNSIGNED,
    AARCH64_SCALED_INDEXED_LOAD, AARCH64_SCAN_BYTE_SEQUENCE, AARCH64_SHIFT_I64, AARCH64_STORE,
    AARCH64_STORE_ENCODED_SCALAR, AARCH64_STORE_INDEXED, AARCH64_STORE_PACKED, AARCH64_STORE64,
    AARCH64_STORE64_PAIR, AARCH64_SUBTRACT_I64, AARCH64_SUBTRACT_I64_IMMEDIATE,
    AARCH64_TRAPPING_BINARY, AARCH64_TRAPPING_CONVERT, AARCH64_TRAPPING_FIXED_PAIR,
    AARCH64_TRAPPING_SHIFT, AARCH64_VECTOR128_TO_FLOAT64, AARCH64_ZERO_BYTES,
    aarch64_aapcs64_normalized_foreign_call_keys, aarch64_aapcs64_register_call_keys,
    aarch64_aapcs64_register_unit_call_keys, aarch64_darwin_normalized_foreign_call_keys,
    aarch64_darwin_register_call_keys, aarch64_darwin_register_unit_call_keys,
    aarch64_register_aggregate_call_keys, aarch64_register_aggregate_return_keys,
    canonical_aarch64_physical_register_model_identity, validated_aarch64_physical_register_model,
};
use crate::register_model::{AARCH64_ACCESSOR_READ, AARCH64_ACCESSOR_WRITE};
use crate::register_model::{call_keys, float_scalar_calls, indirect_results, mixed_calls};
use crate::{
    aarch64_aapcs64_mixed_unit_call_keys, aarch64_darwin_mixed_unit_call_keys,
    aarch64_float_scalar_call_keys, aarch64_float_scalar_return_keys,
    aarch64_indirect_aggregate_call_keys, aarch64_mixed_aggregate_call_keys,
};
use register_model::complement;
use register_model::{
    PreparedRegisterConstraintCatalog, PreservationConvention, RegisterConstraintCatalog,
    RegisterConstraintCatalogValidationError, RegisterConstraintId, RegisterConstraintKey,
    RegisterInstructionConstraint, RegisterOperandAccess, RegisterOperandConstraint,
    ValidatedPhysicalRegisterModel, sorted_units, validate_register_constraint_catalog,
};
use target::Architecture;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64RegisterConstraintCatalogValidationError {
    PhysicalModelArchitectureMismatch, // Physical model is not `Architecture::Aarch64`.
    NonCanonicalPhysicalModel, // Model identity differs from the process-wide canonical AArch64 model.
    Structural(RegisterConstraintCatalogValidationError), // Generic catalog invariants failed.
    TargetSemantics(RegisterConstraintKey), // Row drifted from the canonical AArch64 contract for this key.
}

impl std::fmt::Display for Aarch64RegisterConstraintCatalogValidationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "invalid AArch64 register constraint catalog: {self:?}"
        )
    }
}

impl std::error::Error for Aarch64RegisterConstraintCatalogValidationError {}

pub fn aarch64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> RegisterConstraintCatalog {
    let physical = model.model();
    assert_eq!(physical.architecture, Architecture::Aarch64);

    let view = |name: &str| {
        physical
            .view_named(name)
            .unwrap_or_else(|| panic!("validated AArch64 model must define {name}"))
    };
    let units = |names: &[&str]| {
        sorted_units(
            names
                .iter()
                .flat_map(|name| view(name).units.iter().copied()),
        )
    };
    let fixed = |operand: u16, access: RegisterOperandAccess, name: &str| {
        RegisterOperandConstraint::fixed(operand, access, view(name))
    };
    let allocatable = RegisterOperandConstraint::allocatable;
    let convention = |name: &str| {
        physical
            .convention_named(name)
            .unwrap_or_else(|| panic!("validated AArch64 model must define {name}"))
    };
    let call_operands = || {
        ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
            .into_iter()
            .enumerate()
            .map(|(operand, name)| {
                fixed(
                    u16::try_from(operand).expect("operand index fits u16"),
                    RegisterOperandAccess::Use,
                    name,
                )
            })
            .chain([fixed(8, RegisterOperandAccess::Def, "x0")])
            .collect::<Vec<_>>()
    };
    let use_then_early_clobber = |operands: u16, inputs: u16| {
        (0..operands)
            .map(|operand| {
                let mut row = allocatable(
                    operand,
                    if operand < inputs {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    },
                    GPR64,
                );
                row.early_clobber = operand >= inputs;
                row
            })
            .collect::<Vec<_>>()
    };

    let use_use_def = || {
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            allocatable(2, RegisterOperandAccess::Def, GPR64),
        ]
    };
    let use_def = || {
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ]
    };
    let early_def = |operand: u16| {
        let mut row = allocatable(operand, RegisterOperandAccess::Def, GPR64);
        row.early_clobber = true;
        row
    };

    let call_defs = units(&["x30", "pc"]);
    let nzcv_units = units(&["nzcv"]);
    let pc_units = units(&["pc"]);
    let sp_units = units(&["sp"]);
    let sp_x30_units = units(&["sp", "x30"]);
    let sp_pc_units = units(&["sp", "pc"]);
    // Caller-saved units minus `x30`/`pc` (modeled as `implicit_defs`) and any
    // explicit return registers so no unit is both defined and clobbered.
    let call_clobbers = |convention: &PreservationConvention, defs: &[&str]| {
        convention
            .caller_saved
            .iter()
            .copied()
            .filter(|unit| {
                !call_defs.contains(unit)
                    && !defs
                        .iter()
                        .any(|name| view(name).write_units.contains(unit))
            })
            .collect::<Vec<_>>()
    };
    let all_units = physical
        .units
        .iter()
        .map(|unit| unit.id)
        .collect::<Vec<_>>();
    let common_fixed = units(&["sp", "xzr", "fpcr", "fpsr", "pc"]);
    let aapcs = convention("aapcs64");
    let darwin = convention("darwin-aapcs64");
    let aapcs_x0_clobbers = call_clobbers(aapcs, &["x0"]);
    let darwin_x0_clobbers = call_clobbers(darwin, &["x0"]);
    let instruction_row = |id: RegisterConstraintId,
                           key: RegisterConstraintKey,
                           operands: Vec<RegisterOperandConstraint>| {
        RegisterInstructionConstraint {
            id,
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        }
    };
    let nzcv_defining_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_defs: nzcv_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let nzcv_clobbering_row = |id, key, operands| RegisterInstructionConstraint {
        clobbers: nzcv_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let return_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: sp_x30_units.clone(),
        implicit_defs: pc_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let jump_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: pc_units.clone(),
        implicit_defs: pc_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let sp_use_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: sp_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let call_row =
        |id, key, operands, convention: &PreservationConvention| RegisterInstructionConstraint {
            implicit_uses: sp_pc_units.clone(),
            implicit_defs: call_defs.clone(),
            clobbers: if std::ptr::eq(convention, aapcs) {
                aapcs_x0_clobbers.clone()
            } else if std::ptr::eq(convention, darwin) {
                darwin_x0_clobbers.clone()
            } else {
                call_clobbers(convention, &["x0"])
            },
            ..instruction_row(id, key, operands)
        };
    let register_call_row = |key, convention, args: &[&str], defs: &[&str]| {
        let arity = args.len();
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: args
                .iter()
                .enumerate()
                .map(|(index, name)| fixed(index as u16, RegisterOperandAccess::Use, name))
                .chain(defs.iter().enumerate().map(|(index, name)| {
                    fixed((arity + index) as u16, RegisterOperandAccess::Def, name)
                }))
                .collect(),
            implicit_uses: sp_pc_units.clone(),
            implicit_defs: call_defs.clone(),
            clobbers: call_clobbers(convention, defs),
        }
    };

    let mut constraints = vec![
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_MEMORY_FENCE,
            Vec::new(),
        ),
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_CPU_PAUSE,
            Vec::new(),
        ),
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_PREFETCH_READ,
            vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
        ),
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_ATOMIC_FENCE,
            Vec::new(),
        ),
        jump_row(RegisterConstraintId(0), crate::AARCH64_CRASH, Vec::new()),
        call_row(
            RegisterConstraintId(0),
            AARCH64_AAPCS64_CALL,
            call_operands(),
            aapcs,
        ),
        call_row(
            RegisterConstraintId(1),
            AARCH64_DARWIN_CALL,
            call_operands(),
            darwin,
        ),
        return_row(
            RegisterConstraintId(2),
            AARCH64_AAPCS64_RETURN,
            vec![fixed(0, RegisterOperandAccess::Use, "x0")],
        ),
        return_row(
            RegisterConstraintId(3),
            AARCH64_DARWIN_RETURN,
            vec![fixed(0, RegisterOperandAccess::Use, "x0")],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(4),
            key: AARCH64_LINUX_SYSTEM_CALL,
            operands: ["x8", "x0", "x1", "x2", "x3", "x4", "x5"]
                .into_iter()
                .enumerate()
                .map(|(operand, name)| {
                    fixed(
                        u16::try_from(operand).expect("operand index fits u16"),
                        if operand == 1 {
                            RegisterOperandAccess::UseDef
                        } else {
                            RegisterOperandAccess::Use
                        },
                        name,
                    )
                })
                .collect(),
            implicit_uses: units(&["pc"]),
            implicit_defs: units(&["pc"]),
            clobbers: units(&["nzcv"]),
        },
        RegisterInstructionConstraint {
            id: RegisterConstraintId(5),
            key: AARCH64_INLINE_ASSEMBLY_DEFAULT,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: complement(&all_units, &common_fixed, &[]),
        },
        instruction_row(
            RegisterConstraintId(6),
            AARCH64_MATERIALIZE_I64,
            vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
        ),
        instruction_row(
            RegisterConstraintId(6),
            AARCH64_BYTE_LITERAL_IMAGE_ADDRESS,
            vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(6),
            key: AARCH64_MATERIALIZE_BOOLEAN,
            operands: vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
            implicit_uses: units(&["nzcv"]),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        },
        instruction_row(RegisterConstraintId(7), AARCH64_COPY_I64, use_def()),
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_EXTEND_INTEGER_WORD,
            use_def(),
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key: crate::AARCH64_COUNT_ONES_U64,
            operands: use_def(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(&["q31"]),
        },
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key: crate::AARCH64_COUNT_ONES_U32,
            operands: use_def(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(&["q31"]),
        },
        nzcv_defining_row(
            RegisterConstraintId(8),
            AARCH64_COMPARE_I64_ZERO,
            vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(9),
            key: AARCH64_CONDITIONAL_BRANCH,
            operands: Vec::new(),
            implicit_uses: units(&["nzcv", "pc"]),
            implicit_defs: units(&["pc"]),
            clobbers: Vec::new(),
        },
        instruction_row(RegisterConstraintId(10), AARCH64_ADD_I64, use_use_def()),
        instruction_row(
            RegisterConstraintId(11),
            AARCH64_ADD_I64_IMMEDIATE,
            use_def(),
        ),
        instruction_row(
            RegisterConstraintId(12),
            AARCH64_SUBTRACT_I64,
            use_use_def(),
        ),
        instruction_row(
            RegisterConstraintId(13),
            AARCH64_SUBTRACT_I64_IMMEDIATE,
            use_def(),
        ),
        nzcv_defining_row(
            RegisterConstraintId(16),
            AARCH64_COMPARE_I64,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
            ],
        ),
        nzcv_defining_row(
            RegisterConstraintId(18),
            AARCH64_COMPARE_I64_IMMEDIATE,
            vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
        ),
        return_row(
            RegisterConstraintId(14),
            AARCH64_AAPCS64_RETURN_UNIT,
            Vec::new(),
        ),
        return_row(
            RegisterConstraintId(15),
            AARCH64_DARWIN_RETURN_UNIT,
            Vec::new(),
        ),
        jump_row(RegisterConstraintId(0), AARCH64_JUMP, Vec::new()),
    ];

    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_LOAD64,
        use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_LOAD8_INDEXED,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_SCALED_INDEXED_LOAD,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_LOAD_INDEXED,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_STORE_INDEXED,
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            allocatable(2, RegisterOperandAccess::Use, GPR64),
        ],
    ));
    let q0_units = units(&["q0"]);
    let q0_1_units = units(&["q0", "q1"]);
    let q0_2_units = units(&["q0", "q1", "q2"]);
    let q0_3_units = units(&["q0", "q1", "q2", "q3"]);
    const PACKED_3USE_Q01_KEYS: &[RegisterConstraintKey] = &[
        AARCH64_PACKED_ADD_I16X8,
        AARCH64_PACKED_SUB_I16X8,
        AARCH64_PACKED_SHUFFLE_I16X8,
        AARCH64_PACKED_ADD_U8X16,
        AARCH64_PACKED_MIN_I16X8,
        AARCH64_PACKED_CMPGT_I16X8,
        AARCH64_PACKED_BIT_AND_I16X8,
        AARCH64_PACKED_BIT_ANDNOT_I16X8,
        AARCH64_PACKED_ADD_U32X4,
        AARCH64_PACKED_BIT_XOR_U64X2,
        AARCH64_PACKED_ADD_F32X4,
        AARCH64_PACKED_SUB_F32X4,
        AARCH64_PACKED_MUL_F32X4,
        AARCH64_PACKED_ABS_DIFF_I16X8,
        AARCH64_PACKED_MUL_I16X8,
        AARCH64_PACKED_TBL_U8X16,
        AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16,
        AARCH64_PACKED_BIT_OR_U8X16,
        AARCH64_PACKED_MUL_I32X4,
        AARCH64_PACKED_SUB_I32X4,
        AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
        AARCH64_PACKED_CONCAT_U8X8,
        AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
        AARCH64_PACKED_CMPEQ_U8X16,
        AARCH64_PACKED_CMPGT_I8X16,
        AARCH64_PACKED_BIT_AND_U8X16,
        AARCH64_PACKED_BIT_AND_U32X4,
        AARCH64_PACKED_BIT_ANDNOT_U32X4,
        AARCH64_PACKED_BIT_XOR_U32X4,
        AARCH64_PACKED_BIT_OR_U32X4,
        AARCH64_PACKED_SUB_U8X16,
        AARCH64_PACKED_MIN_U8X16,
        AARCH64_PACKED_MAX_U8X16,
        AARCH64_PACKED_CMPEQ_U32X4,
        AARCH64_PACKED_CMPGT_I32X4,
        AARCH64_PACKED_DIV_F32X4,
        AARCH64_PACKED_ADD_F64X2,
        AARCH64_PACKED_SUB_F64X2,
        AARCH64_PACKED_MUL_F64X2,
        AARCH64_PACKED_DIV_F64X2,
        AARCH64_PACKED_MIN_F32X4,
        AARCH64_PACKED_MAX_F32X4,
        AARCH64_PACKED_MIN_F64X2,
        AARCH64_PACKED_MAX_F64X2,
        AARCH64_PACKED_CMPEQ_F32X4,
        AARCH64_PACKED_CMPLT_F32X4,
        AARCH64_PACKED_CMPLE_F32X4,
        AARCH64_PACKED_CMPEQ_F64X2,
        AARCH64_PACKED_CMPLT_F64X2,
        AARCH64_PACKED_CMPLE_F64X2,
        AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8,
        AARCH64_PACKED_ADD_U64X2,
        AARCH64_PACKED_SUB_U64X2,
        AARCH64_PACKED_MAX_I16X8,
        AARCH64_PACKED_CMPEQ_I16X8,
        AARCH64_PACKED_SATURATING_ADD_U8X16,
        AARCH64_PACKED_SATURATING_SUB_U8X16,
        AARCH64_PACKED_SATURATING_ADD_I8X16,
        AARCH64_PACKED_SATURATING_SUB_I8X16,
        AARCH64_PACKED_SATURATING_ADD_I16X8,
        AARCH64_PACKED_SATURATING_SUB_I16X8,
        AARCH64_PACKED_SATURATING_ADD_U16X8,
        AARCH64_PACKED_SATURATING_SUB_U16X8,
        AARCH64_PACKED_MIN_I8X16,
        AARCH64_PACKED_MAX_I8X16,
        AARCH64_PACKED_MIN_U16X8,
        AARCH64_PACKED_MAX_U16X8,
        AARCH64_PACKED_MIN_I32X4,
        AARCH64_PACKED_MAX_I32X4,
        AARCH64_PACKED_MIN_U32X4,
        AARCH64_PACKED_MAX_U32X4,
        AARCH64_PACKED_AVG_U8X16,
        AARCH64_PACKED_AVG_U16X8,
        AARCH64_PACKED_CMPEQ_U64X2,
        AARCH64_PACKED_CMPGT_I64X2,
    ];
    for &key in PACKED_3USE_Q01_KEYS {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: q0_1_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_MUL_HIGH_I16X8,
        AARCH64_PACKED_MUL_HIGH_U16X8,
        AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: q0_3_units.clone(),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_SHUFFLE_GENERAL_I16X8,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            allocatable(2, RegisterOperandAccess::Use, GPR64),
            early_def(3),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: q0_2_units.clone(),
    });
    for key in [
        AARCH64_PACKED_MOVEMASK_U8X16,
        AARCH64_PACKED_MOVEMASK_U32X4,
        AARCH64_PACKED_MOVEMASK_U64X2,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                early_def(2),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: q0_1_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_UDOT_U8X16_TO_U32X4,
        AARCH64_PACKED_CLMUL_STEP_U64X2,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: q0_2_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_FMA_F32X4,
        AARCH64_PACKED_BIT_SELECT_F32X4,
        AARCH64_PACKED_FMA_F64X2,
        AARCH64_PACKED_TABLE_LOOKUP_2_U8X16,
        crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, GPR64),
                allocatable(3, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: q0_2_units.clone(),
        });
    }
    const PACKED_2USE_Q0_KEYS: &[RegisterConstraintKey] = &[
        AARCH64_PACKED_WIDEN_U8X8_TO_I16X8,
        AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
        AARCH64_PACKED_ABS_I16X8,
        AARCH64_PACKED_ABS_I8X16,
        AARCH64_PACKED_ABS_I32X4,
        AARCH64_PACKED_SQRT_F32X4,
        AARCH64_PACKED_NEG_F32X4,
        AARCH64_PACKED_SQRT_F64X2,
        AARCH64_PACKED_CONVERT_I32X4_TO_F32X4,
        AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
        AARCH64_PACKED_SHIFT_LEFT_I16X8,
        AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8,
        AARCH64_PACKED_SHIFT_LEFT_U64X2,
        AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2,
        AARCH64_PACKED_SHIFT_RIGHT_I16X8,
        AARCH64_PACKED_LOAD_I16X4_ZERO_EXTEND,
        AARCH64_PACKED_WIDEN_U8X4_TO_I16X8,
        AARCH64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING,
        AARCH64_PACKED_SHIFT_RIGHT_I32X4,
        AARCH64_PACKED_WIDEN_I16X4_TO_I32X4,
        AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
        AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
        AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4,
        AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
        AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
        AARCH64_PACKED_SHIFT_LEFT_U32X4,
        AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4,
    ];
    for &key in PACKED_2USE_Q0_KEYS {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: q0_units.clone(),
        });
    }
    for (key, clobbers) in [
        (AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16, q0_1_units.as_slice()),
        (
            AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
            q0_1_units.as_slice(),
        ),
        (AARCH64_PACKED_SHUFFLE_U32X4, q0_1_units.as_slice()),
        (AARCH64_PACKED_DEINTERLEAVE3_U8X16, q0_2_units.as_slice()),
        (AARCH64_PACKED_INTERLEAVE3_U8X16, q0_2_units.as_slice()),
        (AARCH64_PACKED_DEINTERLEAVE4_U8X16, q0_3_units.as_slice()),
        (AARCH64_PACKED_INTERLEAVE4_U8X16, q0_3_units.as_slice()),
        (AARCH64_PACKED_INTERLEAVE4_U8X8, q0_3_units.as_slice()),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: clobbers.to_vec(),
        });
    }
    for (key, operands) in [
        (
            AARCH64_PACKED_LOAD_128,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_STORE_128,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_LOAD_64_ZERO_EXTEND,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_STORE_64,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_LOAD_32_ZERO_EXTEND,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_STORE_32,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_LOAD32_INDEXED,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_STORE32_INDEXED,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
            ],
        ),
        (
            AARCH64_LOAD64_PAIR,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, GPR64),
                allocatable(2, RegisterOperandAccess::Def, GPR64),
            ],
        ),
        (
            AARCH64_STORE64_PAIR,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, GPR64),
            ],
        ),
        (
            AARCH64_PACKED_LOAD128_PAIR,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_STORE128_PAIR,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MATERIALIZE_ZERO,
            vec![allocatable(0, RegisterOperandAccess::Def, VECTOR128)],
        ),
        (
            AARCH64_PACKED_FROM_GPR64_ZERO_EXTEND,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BROADCAST_GPR,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_TO_GPR64,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, GPR64),
            ],
        ),
        (
            AARCH64_PACKED_HIGH_TO_GPR64,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, GPR64),
            ],
        ),
        (
            AARCH64_FLOAT64_TO_VECTOR128,
            vec![
                allocatable(0, RegisterOperandAccess::Use, FLOAT64),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_VECTOR128_TO_FLOAT64,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, FLOAT64),
            ],
        ),
        (
            AARCH64_COPY_FLOAT64,
            vec![
                allocatable(0, RegisterOperandAccess::Use, FLOAT64),
                allocatable(1, RegisterOperandAccess::Def, FLOAT64),
            ],
        ),
        (
            AARCH64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE,
            vec![allocatable(0, RegisterOperandAccess::Def, FLOAT64)],
        ),
        (
            AARCH64_PACKED_FROM_GPR64_PAIR,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ADD_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SUB_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHUFFLE_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ADD_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPGT_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_AND_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_ANDNOT_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ADD_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_XOR_U64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                RegisterOperandConstraint {
                    operand: 2,
                    access: RegisterOperandAccess::Def,
                    class: VECTOR128,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: true,
                },
            ],
        ),
        (
            AARCH64_PACKED_ABS_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ABS_I8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ABS_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SQRT_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_NEG_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_SELECT_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SQRT_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_LEFT_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_LEFT_U64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ADD_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SUB_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MUL_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ABS_DIFF_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MUL_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_TBL_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_OR_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MUL_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_SELECT_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SUB_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPEQ_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SUB_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPEQ_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPGT_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_DIV_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ADD_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SUB_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MUL_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_DIV_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPEQ_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPLT_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPLE_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPEQ_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPLT_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPLE_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ADD_U64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SUB_U64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPEQ_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_ADD_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_SUB_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_ADD_I8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_SUB_I8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_ADD_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_SUB_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_ADD_U16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SATURATING_SUB_U16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_I8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_I8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_U16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_U16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_I32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MIN_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_MAX_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_AVG_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_AVG_U16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPEQ_U64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPGT_I64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CMPGT_I8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_AND_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_LEFT_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_COPY_128_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_AND_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_ANDNOT_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_XOR_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_BIT_OR_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_CONCAT_U8X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                RegisterOperandConstraint {
                    operand: 2,
                    access: RegisterOperandAccess::Def,
                    class: VECTOR128,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: true,
                },
            ],
        ),
        (
            AARCH64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                RegisterOperandConstraint {
                    operand: 2,
                    access: RegisterOperandAccess::Def,
                    class: VECTOR128,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: true,
                },
            ],
        ),
        (
            AARCH64_PACKED_SHUFFLE_U32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                RegisterOperandConstraint {
                    operand: 1,
                    access: RegisterOperandAccess::Def,
                    class: VECTOR128,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: true,
                },
            ],
        ),
    ] {
        let mut row = instruction_row(RegisterConstraintId(0), key, operands);
        if matches!(
            key,
            AARCH64_PACKED_ADD_F32X4_REG
                | AARCH64_PACKED_SUB_F32X4_REG
                | AARCH64_PACKED_MUL_F32X4_REG
        ) {
            row.implicit_uses = units(&["fpcr"]);
        }
        constraints.push(row);
    }
    let neon_q28_30_clobbers = sorted_units(
        ["q28", "q29", "q30"]
            .iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let neon_q28_31_clobbers = units(&["q28", "q29", "q30", "q31"]);
    let early_vec_def = |operand: u16| RegisterOperandConstraint {
        operand,
        access: RegisterOperandAccess::Def,
        class: VECTOR128,
        fixed_view: None,
        tied_to: None,
        early_clobber: true,
    };
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            early_vec_def(1),
            early_vec_def(2),
            early_vec_def(3),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: neon_q28_30_clobbers,
    });
    for (key, scratch_views) in [
        (
            crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_NEON,
            ["q0", "q1", "q2", "q3", "q4"].as_slice(),
        ),
        (
            crate::AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4,
            ["q0", "q1", "q2", "q3", "q4", "q5"].as_slice(),
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                allocatable(2, RegisterOperandAccess::Use, GPR64),
                allocatable(3, RegisterOperandAccess::Use, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(scratch_views),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Use, VECTOR128),
            allocatable(3, RegisterOperandAccess::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["q28", "q29", "q30", "q31"]),
    });
    for (key, scratch_views) in [
        (
            crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON,
            ["q27", "q28", "q29", "q30", "q31"].as_slice(),
        ),
        (
            crate::AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4_REG,
            ["q26", "q27", "q28", "q29", "q30", "q31"].as_slice(),
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Def, VECTOR128),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(scratch_views),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_PACKED_CONVERT_F16X4_F32X4_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["x9"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_PACKED_CONVERT_F16X8_F32X8_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            allocatable(2, RegisterOperandAccess::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["x9"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_PACKED_TBL_U8X16_RAW_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["q29", "q30", "q31"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_PACKED_REDUCE_INT_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["q31"]),
    });
    // Single 16-byte non-temporal store (`mov d(scratch), v(src).d[1]; stnp d(src), d(scratch), [base, #off]`).
    // Reserves both `q30` and `q31` so `scratch` is guaranteed distinct from `src` even when `src == v31`.
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_STORE_128_STREAMING,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["q30", "q31"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_PACKED_SHIFT_LANES_I16X8_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            early_vec_def(1),
            early_vec_def(2),
            early_vec_def(3),
            early_vec_def(4),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: neon_q28_31_clobbers,
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Use, VECTOR128),
            allocatable(3, RegisterOperandAccess::Use, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["q27", "q28", "q29", "q30", "q31"]),
    });
    for key in [
        AARCH64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
        AARCH64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Use, VECTOR128),
                allocatable(4, RegisterOperandAccess::Use, VECTOR128),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(&["q27", "q28", "q29", "q30", "q31"]),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Use, VECTOR128),
            allocatable(3, RegisterOperandAccess::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["q28", "q29", "q30", "q31"]),
    });
    for (key, operands, clobbers) in [
        (
            AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q30", "q31"].as_slice(),
        ),
        (
            AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q30", "q31"].as_slice(),
        ),
        (
            AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q30", "q31"].as_slice(),
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q30", "q31"].as_slice(),
        ),
        (
            AARCH64_PACKED_FMA_F32X4_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q28", "q29", "q30", "q31"].as_slice(),
        ),
        (
            AARCH64_PACKED_FMA_F64X2_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q28", "q29", "q30", "q31"].as_slice(),
        ),
        (
            AARCH64_PACKED_MUL_ADD_I16X8_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Use, VECTOR128),
                allocatable(3, RegisterOperandAccess::Def, VECTOR128),
            ],
            ["q28", "q29", "q30", "q31"].as_slice(),
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(clobbers),
        });
    }
    for key in [
        AARCH64_PACKED_MOVEMASK_U8X16_REG,
        AARCH64_PACKED_MOVEMASK_U32X4_REG,
        AARCH64_PACKED_MOVEMASK_U64X2_REG,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(&["q30", "q31"]),
        });
    }
    for key in [
        AARCH64_PACKED_MUL_HIGH_I16X8_REG,
        AARCH64_PACKED_MUL_HIGH_U16X8_REG,
        AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(&["q28", "q29", "q30", "q31"]),
        });
    }
    for (key, result_access) in [
        (AARCH64_STORE, RegisterOperandAccess::Use),
        (AARCH64_ADDRESS_OFFSET, RegisterOperandAccess::Def),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, result_access, GPR64),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        });
    }
    const CLMUL_SCRATCH: &[&str] = &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"];
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_CLMUL_STEP_U64X2_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            RegisterOperandConstraint {
                operand: 2,
                access: RegisterOperandAccess::Def,
                class: VECTOR128,
                fixed_view: None,
                tied_to: None,
                early_clobber: true,
            },
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(CLMUL_SCRATCH),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_CLMUL_XOR_U64X2_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Use, VECTOR128),
            RegisterOperandConstraint {
                operand: 3,
                access: RegisterOperandAccess::Def,
                class: VECTOR128,
                fixed_view: None,
                tied_to: None,
                early_clobber: true,
            },
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(CLMUL_SCRATCH),
    });
    let mut store_address = allocatable(1, RegisterOperandAccess::Def, GPR64);
    store_address.early_clobber = true;
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        AARCH64_STORE64,
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            store_address,
        ],
    ));
    for key in [
        crate::AARCH64_LOAD8_FRAME,
        crate::AARCH64_LOAD16_FRAME,
        crate::AARCH64_LOAD32_FRAME,
        crate::AARCH64_LOAD64_FRAME,
    ] {
        constraints.push(sp_use_row(
            RegisterConstraintId(0),
            key,
            vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
        ));
    }
    for key in [
        crate::AARCH64_STORE8_FRAME,
        crate::AARCH64_STORE16_FRAME,
        crate::AARCH64_STORE32_FRAME,
    ] {
        constraints.push(sp_use_row(
            RegisterConstraintId(0),
            key,
            vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                store_address,
            ],
        ));
    }
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        crate::AARCH64_PACKED_LOAD_128_FRAME,
        vec![
            allocatable(0, RegisterOperandAccess::Def, VECTOR128),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        crate::AARCH64_PACKED_STORE_128_FRAME,
        vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        crate::AARCH64_PACKED_LOAD_128_FRAME_PAIR,
        vec![
            allocatable(0, RegisterOperandAccess::Def, VECTOR128),
            allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            allocatable(2, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        crate::AARCH64_PACKED_STORE_128_FRAME_PAIR,
        vec![
            allocatable(0, RegisterOperandAccess::Use, VECTOR128),
            allocatable(1, RegisterOperandAccess::Use, VECTOR128),
            allocatable(2, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        crate::AARCH64_LOAD_FLOAT64_FRAME,
        vec![
            allocatable(0, RegisterOperandAccess::Def, FLOAT64),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        crate::AARCH64_STORE_FLOAT64_FRAME,
        vec![
            allocatable(0, RegisterOperandAccess::Use, FLOAT64),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        AARCH64_FRAME_ADDRESS,
        vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
    ));
    // The first eight placements are shared with ordinary AAPCS64. Private
    // direct calls skip the indirect-result register and stop before IP0.
    const ARG_REGS: &[&str] = &[
        "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x13", "x14",
        "x15",
    ];
    const RET_REGS: &[&str] = &["x0", "x1"];
    for (arity, key) in aarch64_aapcs64_register_call_keys().into_iter().enumerate() {
        constraints.push(register_call_row(key, aapcs, &ARG_REGS[..arity], &["x0"]));
    }

    for is_darwin in [false, true] {
        let conv = if is_darwin { darwin } else { aapcs };
        for (key, arity, result_count) in call_keys::register_aggregate_call_shapes(is_darwin) {
            constraints.push(register_call_row(
                key,
                conv,
                &ARG_REGS[..arity],
                &RET_REGS[..result_count],
            ));
        }
        for (index, key) in aarch64_register_aggregate_return_keys(is_darwin)
            .into_iter()
            .enumerate()
        {
            constraints.push(return_row(
                RegisterConstraintId(0),
                key,
                RET_REGS[..index + 1]
                    .iter()
                    .enumerate()
                    .map(|(position, name)| {
                        fixed(position as u16, RegisterOperandAccess::Use, name)
                    })
                    .collect(),
            ));
        }
    }
    for (arity, key) in aarch64_darwin_register_call_keys().into_iter().enumerate() {
        constraints.push(register_call_row(key, darwin, &ARG_REGS[..arity], &["x0"]));
    }

    for (key, syscall_register) in [
        (AARCH64_HOSTED_WRITE_BYTE_I32, "x8"),
        (AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32, "x16"),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
            implicit_uses: units(&["sp", "pc"]),
            implicit_defs: Vec::new(),
            clobbers: units(&["x0", "x1", "x2", syscall_register, "nzcv"]),
        });
    }
    for (key, syscall_register) in [
        (AARCH64_HOSTED_EXIT_PROCESS_I32, "x8"),
        (AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32, "x16"),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
            implicit_uses: units(&["pc"]),
            implicit_defs: Vec::new(),
            clobbers: units(&["x0", syscall_register, "nzcv"]),
        });
    }
    for (arity, unit_key) in aarch64_aapcs64_register_unit_call_keys()
        .into_iter()
        .enumerate()
    {
        constraints.push(register_call_row(unit_key, aapcs, &ARG_REGS[..arity], &[]));
    }
    for (arity, unit_key) in aarch64_darwin_register_unit_call_keys()
        .into_iter()
        .enumerate()
    {
        constraints.push(register_call_row(unit_key, darwin, &ARG_REGS[..arity], &[]));
    }
    for (key, source_class, destination_class) in [
        (AARCH64_LOAD8, GPR64, GPR64),
        (AARCH64_LOAD16, GPR64, GPR64),
        (AARCH64_LOAD32, GPR64, GPR64),
        (AARCH64_FLOAT32_TO_BITS, FLOAT64, GPR64),
        (AARCH64_FLOAT64_TO_BITS, FLOAT64, GPR64),
        (AARCH64_BITS_TO_FLOAT32, GPR64, FLOAT64),
        (AARCH64_BITS_TO_FLOAT64, GPR64, FLOAT64),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, source_class),
                allocatable(1, RegisterOperandAccess::Def, destination_class),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        });
    }
    constraints.push(nzcv_clobbering_row(
        RegisterConstraintId(0),
        crate::AARCH64_STREAMING_COPY,
        use_then_early_clobber(5, 3),
    ));
    constraints.push(nzcv_clobbering_row(
        RegisterConstraintId(0),
        AARCH64_COPY_BYTES,
        use_then_early_clobber(5, 3),
    ));
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_VECTOR_COPY_BYTES,
        operands: use_then_early_clobber(5, 3),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["nzcv", "q0", "q1", "q2", "q3"]),
    });
    constraints.push(nzcv_clobbering_row(
        RegisterConstraintId(0),
        AARCH64_ZERO_BYTES,
        use_then_early_clobber(3, 2),
    ));
    for (key, input_count) in [
        (AARCH64_LOAD_ENCODED_SCALAR, 2),
        (AARCH64_STORE_ENCODED_SCALAR, 3),
    ] {
        constraints.push(nzcv_clobbering_row(
            RegisterConstraintId(0),
            key,
            use_then_early_clobber(6, input_count),
        ));
    }
    constraints.push(nzcv_clobbering_row(
        RegisterConstraintId(0),
        AARCH64_SCAN_BYTE_SEQUENCE,
        use_then_early_clobber(5, 2),
    ));
    constraints.push(nzcv_clobbering_row(
        RegisterConstraintId(0),
        AARCH64_COMPARE_BYTE_SEQUENCES,
        use_then_early_clobber(8, 4),
    ));
    for (key, load) in [(AARCH64_LOAD_PACKED, true), (AARCH64_STORE_PACKED, false)] {
        let mut result = allocatable(
            1,
            if load {
                RegisterOperandAccess::Def
            } else {
                RegisterOperandAccess::Use
            },
            GPR64,
        );
        result.early_clobber = load;
        let scratch = early_def(2);
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                result,
                scratch,
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        });
    }
    constraints.push(nzcv_defining_row(
        RegisterConstraintId(0),
        AARCH64_SATURATING_SUBTRACT_UNSIGNED,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_REMAINDER_I64,
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            early_def(2),
        ],
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_DIVIDE_I64,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_REMAINDER_U64,
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            early_def(2),
        ],
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_DIVIDE_U64,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_MULTIPLY_I64,
        use_use_def(),
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_SHIFT_I64,
        use_use_def(),
    ));
    constraints.push(nzcv_defining_row(
        RegisterConstraintId(0),
        AARCH64_SATURATING_ADD_U64,
        use_use_def(),
    ));
    for key in [
        AARCH64_SATURATING_ADD_CLAMPED,
        AARCH64_SATURATING_SUBTRACT_CLAMPED,
        AARCH64_SATURATING_DIVIDE_SIGNED,
        AARCH64_SATURATING_MULTIPLY_CLAMPED,
        AARCH64_SATURATING_MULTIPLY_U64,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, RegisterOperandAccess::Use, GPR64),
                allocatable(1, RegisterOperandAccess::Use, GPR64),
                early_def(2),
                early_def(3),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: units(&["nzcv"]),
            clobbers: Vec::new(),
        });
    }
    for (key, sources) in [
        (AARCH64_TRAPPING_BINARY, 2),
        (AARCH64_TRAPPING_FIXED_PAIR, 2),
        (AARCH64_TRAPPING_SHIFT, 2),
        (AARCH64_TRAPPING_CONVERT, 1),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: (0..sources)
                .map(|operand| allocatable(operand, RegisterOperandAccess::Use, GPR64))
                .chain((sources..sources + 2).map(early_def))
                .collect(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: units(&["nzcv"]),
        });
    }
    mixed_calls::append_constraints(&mut constraints, model);
    for (key, inputs, outputs, writes_flags) in [
        (crate::AARCH64_ATOMIC_LOAD, 1, 1, false),
        (crate::AARCH64_ATOMIC_STORE, 2, 0, false),
        (crate::AARCH64_ATOMIC_COMPARE_EXCHANGE_ONCE, 3, 2, true),
    ] {
        let mut operands = (0..inputs)
            .map(|operand| allocatable(operand, RegisterOperandAccess::Use, GPR64))
            .collect::<Vec<_>>();
        operands.extend((inputs..inputs + outputs).map(early_def));
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: if writes_flags {
                units(&["nzcv"])
            } else {
                Vec::new()
            },
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_ATOMIC_COMPARE_EXCHANGE_WIDE,
        operands: (0..5)
            .map(|operand| allocatable(operand, RegisterOperandAccess::Use, GPR64))
            .chain((5..7).map(early_def))
            .collect(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["x16", "x17", "nzcv"]),
    });
    for (key, names, comparison) in [
        (
            crate::AARCH64_ATOMIC_UPDATE,
            &["x9", "x10", "x11"][..],
            false,
        ),
        (
            crate::AARCH64_ATOMIC_COMPARE_EXCHANGE,
            &["x9", "x10", "x11", "x12"][..],
            true,
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: names
                .iter()
                .enumerate()
                .map(|(ordinal, name)| {
                    fixed(
                        ordinal as u16,
                        if ordinal + 1 == names.len() {
                            RegisterOperandAccess::Def
                        } else {
                            RegisterOperandAccess::Use
                        },
                        name,
                    )
                })
                .collect(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: sorted_units(
                ["x16", "x17"]
                    .into_iter()
                    .chain(comparison.then_some("nzcv"))
                    .flat_map(|name| view(name).units.iter().copied()),
            ),
        });
    }
    mixed_calls::append_normalized_foreign_constraints(&mut constraints, model);
    super::system_calls::append_constraints(&mut constraints, model);
    float_scalar_calls::append_constraints(&mut constraints, model);
    indirect_results::append_constraints(&mut constraints, model);
    super::vector_calls::append_constraints(&mut constraints, model);
    for (key, inputs) in [
        (crate::AARCH64_IEEE_FLOAT_ARITHMETIC, 2),
        (crate::AARCH64_IEEE_FLOAT_UNARY, 1),
        (crate::AARCH64_IEEE_FLOAT_TERNARY, 3),
    ] {
        let mut operands = (0..inputs)
            .map(|index| allocatable(index, RegisterOperandAccess::Use, GPR64))
            .collect::<Vec<_>>();
        operands.push(allocatable(inputs, RegisterOperandAccess::Def, GPR64));
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: sorted_units(view("fpcr").units.iter().copied()),
            implicit_defs: Vec::new(),
            clobbers: sorted_units(
                ["q16", "q17", "q18"]
                    .into_iter()
                    .flat_map(|name| view(name).units.iter().copied()),
            ),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_SCALAR_FLOAT_BINARY_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, FLOAT64),
            allocatable(1, RegisterOperandAccess::Use, FLOAT64),
            allocatable(2, RegisterOperandAccess::Def, FLOAT64),
        ],
        implicit_uses: sorted_units(view("fpcr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: sorted_units(view("nzcv").units.iter().copied()),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_SCALAR_FLOAT_UNARY_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, FLOAT64),
            allocatable(1, RegisterOperandAccess::Def, FLOAT64),
        ],
        implicit_uses: sorted_units(view("fpcr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_SCALAR_FLOAT_COMPARE_REG,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, FLOAT64),
            allocatable(1, RegisterOperandAccess::Use, FLOAT64),
            allocatable(2, RegisterOperandAccess::Def, GPR64),
        ],
        implicit_uses: sorted_units(view("fpcr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: sorted_units(view("nzcv").units.iter().copied()),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_SCALAR_FLOAT_COMPARE_FLAGS,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, FLOAT64),
            allocatable(1, RegisterOperandAccess::Use, FLOAT64),
        ],
        implicit_uses: sorted_units(view("fpcr").units.iter().copied()),
        implicit_defs: sorted_units(view("nzcv").units.iter().copied()),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_SELECT_I64,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            allocatable(2, RegisterOperandAccess::Def, GPR64),
        ],
        implicit_uses: sorted_units(view("nzcv").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_CONDITIONAL_COMPARE_I64,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
        ],
        implicit_uses: sorted_units(view("nzcv").units.iter().copied()),
        implicit_defs: sorted_units(view("nzcv").units.iter().copied()),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_CONDITIONAL_COMPARE_I64_IMMEDIATE,
        operands: vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
        implicit_uses: sorted_units(view("nzcv").units.iter().copied()),
        implicit_defs: sorted_units(view("nzcv").units.iter().copied()),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_BRANCH_IF_ZERO,
        operands: vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
        implicit_uses: units(&["pc"]),
        implicit_defs: units(&["pc"]),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::AARCH64_MULTIPLY_ADD_I64,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            allocatable(2, RegisterOperandAccess::Use, GPR64),
            allocatable(3, RegisterOperandAccess::Def, GPR64),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    });
    for (key, inputs) in [
        (crate::AARCH64_FLOAT_RESULT_TRAPPING, 1),
        (crate::AARCH64_FLOAT_RESULT_SATURATING, 2),
    ] {
        let scratch: &[&str] = if inputs == 1 {
            &["q16", "nzcv"]
        } else {
            &["q16", "q17", "nzcv"]
        };
        let mut operands = (0..inputs)
            .map(|position| allocatable(position, RegisterOperandAccess::Use, GPR64))
            .collect::<Vec<_>>();
        operands.push(allocatable(inputs, RegisterOperandAccess::Def, GPR64));
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: sorted_units(
                scratch
                    .iter()
                    .flat_map(|name| view(name).units.iter().copied()),
            ),
        });
    }
    for (key, restore) in [
        (crate::AARCH64_SAVE_FLOATING_CONTROL, false),
        (crate::AARCH64_RESTORE_FLOATING_CONTROL, true),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: Vec::new(),
            implicit_uses: units(&["sp", "fpcr"]),
            implicit_defs: if restore {
                units(&["fpcr"])
            } else {
                Vec::new()
            },
            clobbers: units(&["x9", "x16"]),
        });
    }
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_ACCESSOR_READ,
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Def, GPR64),
        ],
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        AARCH64_ACCESSOR_WRITE,
        vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
        ],
    ));
    constraints.push(RegisterInstructionConstraint {
        implicit_uses: sp_units,
        ..instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_CPU_FEATURE_PROBE,
            vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
        )
    });
    for (key, access, scratch) in [
        (
            crate::AARCH64_SYSTEM_REGISTER_READ,
            RegisterOperandAccess::Def,
            &["x9", "x15"][..],
        ),
        (
            crate::AARCH64_SYSTEM_REGISTER_WRITE,
            RegisterOperandAccess::Use,
            &["x9", "x10", "x11", "x15"][..],
        ),
    ] {
        let mut clobbers = scratch
            .iter()
            .flat_map(|name| view(name).units.iter().copied())
            .collect::<Vec<_>>();
        if !clobbers.is_sorted() {
            clobbers.sort_unstable();
        }
        clobbers.dedup();
        constraints.push(RegisterInstructionConstraint {
            clobbers,
            ..instruction_row(
                RegisterConstraintId(0),
                key,
                vec![allocatable(0, access, GPR64)],
            )
        });
    }
    if !constraints.is_sorted_by_key(|constraint| constraint.key) {
        constraints.sort_by_key(|constraint| constraint.key);
    }
    for (id, constraint) in constraints.iter_mut().enumerate() {
        constraint.id =
            RegisterConstraintId(u16::try_from(id).expect("constraint roster fits u16"));
    }
    RegisterConstraintCatalog {
        architecture: Architecture::Aarch64,
        required: {
            let mut required = AARCH64_REQUIRED_REGISTER_CONSTRAINTS.to_vec();
            for keys in [
                aarch64_aapcs64_register_call_keys(),
                aarch64_darwin_register_call_keys(),
                aarch64_aapcs64_register_unit_call_keys(),
                aarch64_darwin_register_unit_call_keys(),
            ] {
                required.extend(keys);
            }
            required.extend(aarch64_aapcs64_mixed_unit_call_keys());
            required.extend(aarch64_darwin_mixed_unit_call_keys());
            for darwin in [false, true] {
                required.extend(aarch64_float_scalar_call_keys(darwin));
                required.extend(aarch64_float_scalar_return_keys(darwin));
                required.extend(aarch64_indirect_aggregate_call_keys(darwin));
                required.extend(aarch64_register_aggregate_call_keys(darwin));
                required.extend(aarch64_mixed_aggregate_call_keys(darwin));
                required.extend(aarch64_register_aggregate_return_keys(darwin));
                required.extend(super::vector_calls::aarch64_vector128_unit_call_keys(
                    darwin,
                ));
                required.extend(super::vector_calls::aarch64_vector128_scalar_call_keys(
                    darwin,
                ));
                required.extend(super::vector_calls::aarch64_vector128_aggregate_call_keys(
                    darwin,
                ));
                required.push(super::vector_calls::aarch64_vector128_return_key(darwin));
            }
            required.extend(aarch64_aapcs64_normalized_foreign_call_keys());
            required.extend(aarch64_darwin_normalized_foreign_call_keys());
            required.extend(super::system_calls::aarch64_linux_system_call_keys());
            if !required.is_sorted() {
                required.sort_unstable();
            }
            required
        },
        constraints,
    }
}

fn check_aarch64_catalog_model(
    model: &ValidatedPhysicalRegisterModel,
) -> Result<(), Aarch64RegisterConstraintCatalogValidationError> {
    if model.model().architecture != Architecture::Aarch64 {
        return Err(
            Aarch64RegisterConstraintCatalogValidationError::PhysicalModelArchitectureMismatch,
        );
    }
    if model.identity() != canonical_aarch64_physical_register_model_identity() {
        return Err(Aarch64RegisterConstraintCatalogValidationError::NonCanonicalPhysicalModel);
    }
    Ok(())
}

pub fn prepare_aarch64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> Result<PreparedRegisterConstraintCatalog, Aarch64RegisterConstraintCatalogValidationError> {
    check_aarch64_catalog_model(model)?;
    Ok(canonical_aarch64_register_constraint_catalog().clone())
}

// Built and validated once per process so `prepare_*` and `*_for` reuse the
// canonical catalog instead of rebuilding and sorting every row on each compile.
pub(crate) fn canonical_aarch64_register_constraint_catalog()
-> &'static PreparedRegisterConstraintCatalog {
    static CANONICAL: std::sync::OnceLock<PreparedRegisterConstraintCatalog> =
        std::sync::OnceLock::new();
    CANONICAL.get_or_init(|| {
        register_model::produce_register_constraint_catalog(
            validated_aarch64_physical_register_model(),
            aarch64_register_constraint_catalog,
        )
    })
}

// Structural validation checks class/unit well-formedness; the canonical row
// diff catches class-compatible corruptions (such as swapping `x4` for `x3`).
pub fn validate_aarch64_register_constraint_catalog(
    catalog: RegisterConstraintCatalog,
    model: &ValidatedPhysicalRegisterModel,
) -> Result<PreparedRegisterConstraintCatalog, Aarch64RegisterConstraintCatalogValidationError> {
    check_aarch64_catalog_model(model)?;
    let validated = validate_register_constraint_catalog(catalog, model)
        .map_err(Aarch64RegisterConstraintCatalogValidationError::Structural)?;
    let canonical = aarch64_register_constraint_catalog_for(model);
    if let Some(key) = register_model::canonical_row_mismatch(validated.catalog(), &canonical) {
        return Err(Aarch64RegisterConstraintCatalogValidationError::TargetSemantics(key));
    }
    Ok(validated)
}

pub fn aarch64_register_constraint_catalog_for(
    model: &ValidatedPhysicalRegisterModel,
) -> std::borrow::Cow<'static, RegisterConstraintCatalog> {
    if model.identity() == canonical_aarch64_physical_register_model_identity() {
        std::borrow::Cow::Borrowed(canonical_aarch64_register_constraint_catalog().catalog())
    } else {
        std::borrow::Cow::Owned(aarch64_register_constraint_catalog(model))
    }
}
