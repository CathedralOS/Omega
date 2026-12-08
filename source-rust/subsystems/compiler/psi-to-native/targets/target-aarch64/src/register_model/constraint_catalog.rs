use crate::register_model::physical_model::{FLOAT64, GPR64, VECTOR128};
use crate::register_model::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64, AARCH64_AAPCS64_RETURN,
    AARCH64_AAPCS64_RETURN_UNIT, AARCH64_ADD_I64, AARCH64_ADD_I64_IMMEDIATE,
    AARCH64_ADDRESS_OFFSET, AARCH64_BITS_TO_FLOAT32, AARCH64_BITS_TO_FLOAT64,
    AARCH64_BYTE_LITERAL_IMAGE_ADDRESS, AARCH64_COMPARE_BYTE_SEQUENCES, AARCH64_COMPARE_I64,
    AARCH64_COMPARE_I64_IMMEDIATE, AARCH64_COMPARE_I64_ZERO, AARCH64_CONDITIONAL_BRANCH,
    AARCH64_COPY_BYTES, AARCH64_COPY_FLOAT64, AARCH64_COPY_I64, AARCH64_DARWIN_CALL,
    AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32, AARCH64_DARWIN_HOSTED_READ_BYTE,
    AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32, AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT,
    AARCH64_DIVIDE_I64, AARCH64_DIVIDE_U64, AARCH64_FLOAT32_TO_BITS, AARCH64_FLOAT64_TO_BITS,
    AARCH64_FLOAT64_TO_VECTOR128, AARCH64_FRAME_ADDRESS, AARCH64_HOSTED_EXIT_PROCESS_I32,
    AARCH64_HOSTED_READ_BYTE, AARCH64_HOSTED_WRITE_BYTE_I32, AARCH64_INLINE_ASSEMBLY_DEFAULT,
    AARCH64_JUMP, AARCH64_LINUX_SYSTEM_CALL, AARCH64_LOAD_ENCODED_SCALAR, AARCH64_LOAD_PACKED,
    AARCH64_LOAD8, AARCH64_LOAD8_INDEXED, AARCH64_LOAD16, AARCH64_LOAD32, AARCH64_LOAD64,
    AARCH64_MATERIALIZE_BOOLEAN, AARCH64_MATERIALIZE_I64,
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
    AARCH64_PACKED_BIT_SELECT_I16X8_REG, AARCH64_PACKED_BIT_XOR_U32X4,
    AARCH64_PACKED_BIT_XOR_U32X4_REG, AARCH64_PACKED_BIT_XOR_U64X2,
    AARCH64_PACKED_BIT_XOR_U64X2_REG, AARCH64_PACKED_CLMUL_STEP_U64X2,
    AARCH64_PACKED_CLMUL_STEP_U64X2_REG, AARCH64_PACKED_CLMUL_XOR_U64X2_REG,
    AARCH64_PACKED_CMPEQ_F32X4, AARCH64_PACKED_CMPEQ_F32X4_REG, AARCH64_PACKED_CMPEQ_F64X2,
    AARCH64_PACKED_CMPEQ_F64X2_REG, AARCH64_PACKED_CMPEQ_I16X8, AARCH64_PACKED_CMPEQ_I16X8_REG,
    AARCH64_PACKED_CMPEQ_U8X16, AARCH64_PACKED_CMPEQ_U8X16_REG, AARCH64_PACKED_CMPEQ_U32X4,
    AARCH64_PACKED_CMPEQ_U32X4_REG, AARCH64_PACKED_CMPEQ_U64X2, AARCH64_PACKED_CMPEQ_U64X2_REG,
    AARCH64_PACKED_CMPGT_I8X16, AARCH64_PACKED_CMPGT_I8X16_REG, AARCH64_PACKED_CMPGT_I16X8,
    AARCH64_PACKED_CMPGT_I16X8_REG, AARCH64_PACKED_CMPGT_I32X4, AARCH64_PACKED_CMPGT_I32X4_REG,
    AARCH64_PACKED_CMPGT_I64X2, AARCH64_PACKED_CMPGT_I64X2_REG, AARCH64_PACKED_CMPLE_F32X4,
    AARCH64_PACKED_CMPLE_F32X4_REG, AARCH64_PACKED_CMPLE_F64X2, AARCH64_PACKED_CMPLE_F64X2_REG,
    AARCH64_PACKED_CMPLT_F32X4, AARCH64_PACKED_CMPLT_F32X4_REG, AARCH64_PACKED_CMPLT_F64X2,
    AARCH64_PACKED_CMPLT_F64X2_REG, AARCH64_PACKED_CONCAT_U8X8, AARCH64_PACKED_CONCAT_U8X8_REG,
    AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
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
    AARCH64_PACKED_LOAD_128, AARCH64_PACKED_LOAD_I16X4_ZERO_EXTEND,
    AARCH64_PACKED_MATERIALIZE_ZERO, AARCH64_PACKED_MAX_I8X16, AARCH64_PACKED_MAX_I8X16_REG,
    AARCH64_PACKED_MAX_I16X8, AARCH64_PACKED_MAX_I16X8_REG, AARCH64_PACKED_MAX_I32X4,
    AARCH64_PACKED_MAX_I32X4_REG, AARCH64_PACKED_MAX_U8X16, AARCH64_PACKED_MAX_U8X16_REG,
    AARCH64_PACKED_MAX_U16X8, AARCH64_PACKED_MAX_U16X8_REG, AARCH64_PACKED_MAX_U32X4,
    AARCH64_PACKED_MAX_U32X4_REG, AARCH64_PACKED_MIN_I8X16, AARCH64_PACKED_MIN_I8X16_REG,
    AARCH64_PACKED_MIN_I16X8, AARCH64_PACKED_MIN_I16X8_REG, AARCH64_PACKED_MIN_I32X4,
    AARCH64_PACKED_MIN_I32X4_REG, AARCH64_PACKED_MIN_U8X16, AARCH64_PACKED_MIN_U8X16_REG,
    AARCH64_PACKED_MIN_U16X8, AARCH64_PACKED_MIN_U16X8_REG, AARCH64_PACKED_MIN_U32X4,
    AARCH64_PACKED_MIN_U32X4_REG, AARCH64_PACKED_MOVEMASK_U8X16,
    AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4, AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
    AARCH64_PACKED_MUL_F32X4, AARCH64_PACKED_MUL_F32X4_REG, AARCH64_PACKED_MUL_F64X2,
    AARCH64_PACKED_MUL_F64X2_REG, AARCH64_PACKED_MUL_HIGH_I16X8, AARCH64_PACKED_MUL_HIGH_I16X8_REG,
    AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8, AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    AARCH64_PACKED_MUL_HIGH_U16X8, AARCH64_PACKED_MUL_HIGH_U16X8_REG, AARCH64_PACKED_MUL_I16X8,
    AARCH64_PACKED_MUL_I16X8_REG, AARCH64_PACKED_MUL_I32X4, AARCH64_PACKED_MUL_I32X4_REG,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
    AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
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
    AARCH64_PACKED_SHUFFLE_I16X8, AARCH64_PACKED_SHUFFLE_I16X8_REG, AARCH64_PACKED_SQRT_F32X4,
    AARCH64_PACKED_SQRT_F32X4_REG, AARCH64_PACKED_SQRT_F64X2, AARCH64_PACKED_SQRT_F64X2_REG,
    AARCH64_PACKED_STORE_32, AARCH64_PACKED_STORE_64, AARCH64_PACKED_STORE_128,
    AARCH64_PACKED_SUB_F32X4, AARCH64_PACKED_SUB_F32X4_REG, AARCH64_PACKED_SUB_F64X2,
    AARCH64_PACKED_SUB_F64X2_REG, AARCH64_PACKED_SUB_I16X8, AARCH64_PACKED_SUB_I16X8_REG,
    AARCH64_PACKED_SUB_I32X4, AARCH64_PACKED_SUB_I32X4_REG, AARCH64_PACKED_SUB_U8X16,
    AARCH64_PACKED_SUB_U8X16_REG, AARCH64_PACKED_SUB_U64X2, AARCH64_PACKED_SUB_U64X2_REG,
    AARCH64_PACKED_TBL_U8X16, AARCH64_PACKED_TBL_U8X16_REG, AARCH64_PACKED_TO_GPR64,
    AARCH64_PACKED_UDOT_U8X16_TO_U32X4, AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG,
    AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8, AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
    AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4, AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
    AARCH64_PACKED_WIDEN_I16X4_TO_I32X4, AARCH64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
    AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4, AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
    AARCH64_PACKED_WIDEN_U8X4_TO_I16X8, AARCH64_PACKED_WIDEN_U8X8_TO_I16X8,
    AARCH64_PACKED_WIDEN_U8X8_TO_I16X8_REG, AARCH64_REMAINDER_I64, AARCH64_REMAINDER_U64,
    AARCH64_REQUIRED_REGISTER_CONSTRAINTS, AARCH64_SATURATING_ADD_CLAMPED,
    AARCH64_SATURATING_ADD_U64, AARCH64_SATURATING_DIVIDE_SIGNED,
    AARCH64_SATURATING_MULTIPLY_CLAMPED, AARCH64_SATURATING_MULTIPLY_U64,
    AARCH64_SATURATING_SUBTRACT_CLAMPED, AARCH64_SATURATING_SUBTRACT_UNSIGNED,
    AARCH64_SCALED_INDEXED_LOAD, AARCH64_SCAN_BYTE_SEQUENCE, AARCH64_SHIFT_I64, AARCH64_STORE,
    AARCH64_STORE_ENCODED_SCALAR, AARCH64_STORE_PACKED, AARCH64_STORE64, AARCH64_SUBTRACT_I64,
    AARCH64_SUBTRACT_I64_IMMEDIATE, AARCH64_TRAPPING_BINARY, AARCH64_TRAPPING_CONVERT,
    AARCH64_TRAPPING_FIXED_PAIR, AARCH64_TRAPPING_SHIFT, AARCH64_VECTOR128_TO_FLOAT64,
    AARCH64_ZERO_BYTES, aarch64_aapcs64_normalized_foreign_call_keys,
    aarch64_aapcs64_register_call_keys, aarch64_aapcs64_register_unit_call_keys,
    aarch64_darwin_normalized_foreign_call_keys, aarch64_darwin_register_call_keys,
    aarch64_darwin_register_unit_call_keys, aarch64_register_aggregate_call_keys,
    aarch64_register_aggregate_return_keys, canonical_aarch64_physical_register_model_identity,
    validated_aarch64_physical_register_model,
};
use crate::register_model::{AARCH64_ACCESSOR_READ, AARCH64_ACCESSOR_WRITE};
use crate::register_model::{float_scalar_calls, indirect_results, mixed_calls};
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
    PhysicalModelArchitectureMismatch,
    NonCanonicalPhysicalModel,
    Structural(RegisterConstraintCatalogValidationError),
    TargetSemantics(RegisterConstraintKey),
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
    let merged_units = |base: Vec<register_model::RegisterUnitId>, names: &[&str]| {
        let mut units = base;
        for name in names {
            units.extend(view(name).units.iter().copied());
        }
        units.sort_unstable();
        units.dedup();
        units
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

    let sp_units = view("sp").units.clone();
    let pc_units = view("pc").units.clone();
    let link_units = view("x30").units.clone();
    let x0_units = view("x0").units.clone();
    let call_uses = sorted_units(sp_units.iter().copied().chain(pc_units.iter().copied()));
    let call_defs = sorted_units(link_units.iter().copied().chain(pc_units.iter().copied()));
    let call_clobbers = |convention: &PreservationConvention| {
        convention
            .caller_saved
            .iter()
            .copied()
            .filter(|unit| !x0_units.contains(unit) && !call_defs.contains(unit))
            .collect::<Vec<_>>()
    };
    let return_uses = sorted_units(sp_units.iter().copied().chain(link_units.iter().copied()));
    let all_units = physical
        .units
        .iter()
        .map(|unit| unit.id)
        .collect::<Vec<_>>();
    let common_fixed = sorted_units(
        sp_units
            .iter()
            .copied()
            .chain(view("xzr").units.iter().copied())
            .chain(view("fpcr").units.iter().copied())
            .chain(view("fpsr").units.iter().copied())
            .chain(pc_units.iter().copied()),
    );
    let aapcs = convention("aapcs64");
    let darwin = convention("darwin-aapcs64");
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
        implicit_defs: view("nzcv").units.clone(),
        ..instruction_row(id, key, operands)
    };
    let nzcv_clobbering_row = |id, key, operands| RegisterInstructionConstraint {
        clobbers: view("nzcv").units.clone(),
        ..instruction_row(id, key, operands)
    };
    let return_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: return_uses.clone(),
        implicit_defs: pc_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let jump_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: pc_units.clone(),
        implicit_defs: pc_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let sp_use_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: view("sp").units.clone(),
        ..instruction_row(id, key, operands)
    };
    let call_row =
        |id, key, operands, convention: &PreservationConvention| RegisterInstructionConstraint {
            implicit_uses: call_uses.clone(),
            implicit_defs: call_defs.clone(),
            clobbers: call_clobbers(convention),
            ..instruction_row(id, key, operands)
        };

    let mut constraints = vec![
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_MEMORY_FENCE,
            Vec::new(),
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
        call_row(
            RegisterConstraintId(17),
            AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64,
            vec![
                fixed(0, RegisterOperandAccess::Use, "x0"),
                fixed(1, RegisterOperandAccess::Use, "x1"),
                fixed(2, RegisterOperandAccess::Def, "x0"),
            ],
            aapcs,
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
            implicit_uses: pc_units.clone(),
            implicit_defs: pc_units.clone(),
            clobbers: view("nzcv").units.clone(),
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
            implicit_uses: view("nzcv").units.clone(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        },
        instruction_row(RegisterConstraintId(7), AARCH64_COPY_I64, use_def()),
        instruction_row(
            RegisterConstraintId(0),
            crate::AARCH64_EXTEND_INTEGER_WORD,
            use_def(),
        ),
        nzcv_defining_row(
            RegisterConstraintId(8),
            AARCH64_COMPARE_I64_ZERO,
            vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(9),
            key: AARCH64_CONDITIONAL_BRANCH,
            operands: Vec::new(),
            implicit_uses: sorted_units(
                view("nzcv")
                    .units
                    .iter()
                    .copied()
                    .chain(view("pc").units.iter().copied()),
            ),
            implicit_defs: view("pc").units.clone(),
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
        RegisterInstructionConstraint {
            id: RegisterConstraintId(15),
            key: AARCH64_DARWIN_RETURN_UNIT,
            operands: Vec::new(),
            implicit_uses: return_uses,
            implicit_defs: pc_units.clone(),
            clobbers: Vec::new(),
        },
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
    let q0_units = view("q0").units.clone();
    let mut q0_q1_units = q0_units.clone();
    q0_q1_units.extend_from_slice(&view("q1").units);
    q0_q1_units.sort_unstable();
    q0_q1_units.dedup();
    let mut q0_q1_q2_units = q0_q1_units.clone();
    q0_q1_q2_units.extend_from_slice(&view("q2").units);
    q0_q1_q2_units.sort_unstable();
    q0_q1_q2_units.dedup();
    let mut q0_q1_q2_q3_units = q0_q1_q2_units.clone();
    q0_q1_q2_q3_units.extend_from_slice(&view("q3").units);
    q0_q1_q2_q3_units.sort_unstable();
    q0_q1_q2_q3_units.dedup();
    for key in [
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
            clobbers: q0_q1_units.clone(),
        });
    }
    {
        let mut clobbers = q0_q1_units.clone();
        clobbers.extend_from_slice(&view("q2").units);
        clobbers.extend_from_slice(&view("q3").units);
        clobbers.sort_unstable();
        clobbers.dedup();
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
                clobbers: clobbers.clone(),
            });
        }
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
        clobbers: q0_q1_q2_units.clone(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_PACKED_MOVEMASK_U8X16,
        operands: vec![
            allocatable(0, RegisterOperandAccess::Use, GPR64),
            allocatable(1, RegisterOperandAccess::Use, GPR64),
            early_def(2),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: q0_q1_units.clone(),
    });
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
            clobbers: q0_q1_q2_units.clone(),
        });
    }
    for key in [AARCH64_PACKED_FMA_F32X4, AARCH64_PACKED_FMA_F64X2] {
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
            clobbers: q0_q1_q2_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_WIDEN_U8X8_TO_I16X8,
        AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
        AARCH64_PACKED_ABS_I16X8,
        AARCH64_PACKED_ABS_I8X16,
        AARCH64_PACKED_ABS_I32X4,
        AARCH64_PACKED_SQRT_F32X4,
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
            clobbers: q0_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16,
        AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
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
            clobbers: q0_q1_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_DEINTERLEAVE3_U8X16,
        AARCH64_PACKED_INTERLEAVE3_U8X16,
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
            clobbers: q0_q1_q2_units.clone(),
        });
    }
    for key in [
        AARCH64_PACKED_DEINTERLEAVE4_U8X16,
        AARCH64_PACKED_INTERLEAVE4_U8X16,
        AARCH64_PACKED_INTERLEAVE4_U8X8,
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
            clobbers: q0_q1_q2_q3_units.clone(),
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
            AARCH64_PACKED_FMA_F32X4_REG,
            vec![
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
        ),
        (
            AARCH64_PACKED_FMA_F64X2_REG,
            vec![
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
    ] {
        constraints.push(instruction_row(RegisterConstraintId(0), key, operands));
    }
    let neon_q28_30_clobbers = sorted_units(
        ["q28", "q29", "q30"]
            .iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let neon_q28_31_clobbers = sorted_units(
        ["q28", "q29", "q30", "q31"]
            .iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let neon_q27_31_clobbers = sorted_units(
        ["q27", "q28", "q29", "q30", "q31"]
            .iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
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
        clobbers: neon_q27_31_clobbers.clone(),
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
            clobbers: neon_q27_31_clobbers.clone(),
        });
    }
    for (key, operands) in [
        (
            AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Use, VECTOR128),
                allocatable(2, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
        (
            AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
            vec![
                allocatable(0, RegisterOperandAccess::Use, VECTOR128),
                allocatable(1, RegisterOperandAccess::Def, VECTOR128),
            ],
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: view("q31").units.clone(),
        });
    }
    {
        let mut clobbers: Vec<_> = ["q28", "q29", "q30", "q31"]
            .iter()
            .flat_map(|name| view(name).units.iter().copied())
            .collect();
        clobbers.sort_unstable();
        clobbers.dedup();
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
                clobbers: clobbers.clone(),
            });
        }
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
    let clmul_clobbers: Vec<_> = ["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"]
        .iter()
        .flat_map(|name| view(name).units.iter().copied())
        .collect();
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
        clobbers: clmul_clobbers.clone(),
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
        clobbers: clmul_clobbers,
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
    constraints.push(sp_use_row(
        RegisterConstraintId(0),
        AARCH64_FRAME_ADDRESS,
        vec![allocatable(0, RegisterOperandAccess::Def, GPR64)],
    ));
    let scalar_call = constraints
        .iter()
        .find(|row| row.key == AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64)
        .expect("pair call row")
        .clone();
    for (arity, key) in aarch64_aapcs64_register_call_keys().into_iter().enumerate() {
        if key == AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64 {
            continue;
        }
        let mut call = scalar_call.clone();
        call.key = key;
        call.operands = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
            .into_iter()
            .take(arity)
            .enumerate()
            .map(|(index, name)| fixed(index as u16, RegisterOperandAccess::Use, name))
            .chain([fixed(arity as u16, RegisterOperandAccess::Def, "x0")])
            .collect();
        constraints.push(call);
    }

    let abi_call = constraints
        .iter()
        .find(|row| row.key == AARCH64_DARWIN_CALL)
        .expect("canonical ABI call row")
        .clone();
    for darwin in [false, true] {
        for (index, key) in aarch64_register_aggregate_call_keys(darwin)
            .into_iter()
            .enumerate()
        {
            let arity = index % 9;
            let result_count = index / 9 + 1;
            let mut call = if darwin {
                abi_call.clone()
            } else {
                scalar_call.clone()
            };
            call.key = key;
            call.operands = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
                .into_iter()
                .take(arity)
                .enumerate()
                .map(|(index, name)| fixed(index as u16, RegisterOperandAccess::Use, name))
                .chain(["x0", "x1"].into_iter().take(result_count).enumerate().map(
                    |(index, name)| fixed((arity + index) as u16, RegisterOperandAccess::Def, name),
                ))
                .collect();
            for name in ["x0", "x1"].into_iter().take(result_count) {
                call.clobbers
                    .retain(|unit| !view(name).write_units.contains(unit));
            }
            constraints.push(call);
        }
        let source_key = if darwin {
            AARCH64_DARWIN_RETURN
        } else {
            AARCH64_AAPCS64_RETURN
        };
        let returned = constraints
            .iter()
            .find(|row| row.key == source_key)
            .expect("canonical return row")
            .clone();
        for (index, key) in aarch64_register_aggregate_return_keys(darwin)
            .into_iter()
            .enumerate()
        {
            let mut row = returned.clone();
            row.key = key;
            row.operands = ["x0", "x1"]
                .into_iter()
                .take(index + 1)
                .enumerate()
                .map(|(index, name)| fixed(index as u16, RegisterOperandAccess::Use, name))
                .collect();
            constraints.push(row);
        }
    }
    for (arity, key) in aarch64_darwin_register_call_keys().into_iter().enumerate() {
        let mut call = abi_call.clone();
        call.key = key;
        call.operands = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
            .into_iter()
            .take(arity)
            .enumerate()
            .map(|(index, name)| fixed(index as u16, RegisterOperandAccess::Use, name))
            .chain([fixed(arity as u16, RegisterOperandAccess::Def, "x0")])
            .collect();
        constraints.push(call);
    }

    for (key, syscall_register) in [
        (AARCH64_HOSTED_READ_BYTE, "x8"),
        (AARCH64_DARWIN_HOSTED_READ_BYTE, "x16"),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: Vec::new(),
            implicit_uses: merged_units(view("sp").units.clone(), &["pc"]),
            implicit_defs: Vec::new(),
            clobbers: merged_units(
                Vec::new(),
                &["x0", "x1", "x2", syscall_register, "x9", "nzcv"],
            ),
        });
    }
    for (key, syscall_register) in [
        (AARCH64_HOSTED_WRITE_BYTE_I32, "x8"),
        (AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32, "x16"),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![allocatable(0, RegisterOperandAccess::Use, GPR64)],
            implicit_uses: merged_units(view("sp").units.clone(), &["pc"]),
            implicit_defs: Vec::new(),
            clobbers: merged_units(Vec::new(), &["x0", "x1", "x2", syscall_register, "nzcv"]),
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
            implicit_uses: view("pc").units.clone(),
            implicit_defs: Vec::new(),
            clobbers: merged_units(Vec::new(), &["x0", syscall_register, "nzcv"]),
        });
    }
    for (scalar_key, unit_key) in aarch64_aapcs64_register_call_keys()
        .into_iter()
        .zip(aarch64_aapcs64_register_unit_call_keys())
        .chain(
            aarch64_darwin_register_call_keys()
                .into_iter()
                .zip(aarch64_darwin_register_unit_call_keys()),
        )
    {
        let mut call = constraints
            .iter()
            .find(|row| row.key == scalar_key)
            .expect("canonical scalar call row")
            .clone();
        call.key = unit_key;
        call.operands.pop();
        call.clobbers = sorted_units(
            call.clobbers
                .into_iter()
                .chain(view("x0").units.iter().copied()),
        );
        constraints.push(call);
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
        AARCH64_COPY_BYTES,
        use_then_early_clobber(5, 3),
    ));
    constraints.push(nzcv_clobbering_row(
        RegisterConstraintId(0),
        AARCH64_ZERO_BYTES,
        use_then_early_clobber(3, 2),
    ));
    for (key, input_count) in [
        (AARCH64_LOAD_ENCODED_SCALAR, 2),
        (AARCH64_STORE_ENCODED_SCALAR, 3),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: use_then_early_clobber(6, input_count),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: view("nzcv").units.clone(),
        });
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
            implicit_defs: view("nzcv").units.clone(),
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
            clobbers: view("nzcv").units.clone(),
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
                view("nzcv").units.clone()
            } else {
                Vec::new()
            },
        });
    }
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
            RegisterOperandConstraint {
                operand: 2,
                access: RegisterOperandAccess::Def,
                class: FLOAT64,
                fixed_view: None,
                tied_to: None,
                early_clobber: true,
            },
        ],
        implicit_uses: sorted_units(view("fpcr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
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
        let mut implicit_uses = view("sp").units.clone();
        implicit_uses.extend(view("fpcr").units.iter().copied());
        implicit_uses.sort_unstable();
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: Vec::new(),
            implicit_uses,
            implicit_defs: if restore {
                view("fpcr").units.clone()
            } else {
                Vec::new()
            },
            clobbers: {
                let mut units = view("x9").units.clone();
                units.extend(view("x16").units.iter().copied());
                units.sort_unstable();
                units
            },
        });
    }
    for (key, template) in [
        (AARCH64_ACCESSOR_READ, AARCH64_LOAD32),
        (AARCH64_ACCESSOR_WRITE, AARCH64_STORE),
    ] {
        let mut row = constraints
            .iter()
            .find(|row| row.key == template)
            .expect("canonical scalar transfer")
            .clone();
        row.key = key;
        constraints.push(row);
    }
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
        clobbers.sort_unstable();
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
    constraints.sort_by_key(|constraint| constraint.key);
    for (id, constraint) in constraints.iter_mut().enumerate() {
        constraint.id =
            RegisterConstraintId(u16::try_from(id).expect("constraint roster fits u16"));
    }
    RegisterConstraintCatalog {
        architecture: Architecture::Aarch64,
        required: {
            let mut required = AARCH64_REQUIRED_REGISTER_CONSTRAINTS.to_vec();
            required.extend(aarch64_aapcs64_mixed_unit_call_keys());
            required.extend(aarch64_darwin_mixed_unit_call_keys());
            for darwin in [false, true] {
                required.extend(aarch64_float_scalar_call_keys(darwin));
                required.extend(aarch64_float_scalar_return_keys(darwin));
                required.extend(aarch64_indirect_aggregate_call_keys(darwin));
                required.extend(aarch64_register_aggregate_call_keys(darwin));
                required.extend(aarch64_mixed_aggregate_call_keys(darwin));
                required.extend(aarch64_register_aggregate_return_keys(darwin));
            }
            required.extend(aarch64_aapcs64_normalized_foreign_call_keys());
            required.extend(aarch64_darwin_normalized_foreign_call_keys());
            required.extend(super::system_calls::aarch64_linux_system_call_keys());
            required.sort_unstable();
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

fn canonical_aarch64_register_constraint_catalog() -> &'static PreparedRegisterConstraintCatalog {
    static CANONICAL: std::sync::OnceLock<PreparedRegisterConstraintCatalog> =
        std::sync::OnceLock::new();
    CANONICAL.get_or_init(|| {
        register_model::produce_register_constraint_catalog(
            validated_aarch64_physical_register_model(),
            aarch64_register_constraint_catalog,
        )
    })
}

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
