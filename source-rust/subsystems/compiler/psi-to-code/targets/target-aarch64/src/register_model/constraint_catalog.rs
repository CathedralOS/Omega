// Assembles, caches, and validates the canonical AArch64 register-constraint
// catalog across scalar, SIMD, atomic, floating-point, syscall, and call rows.

use super::operation_keys::*;
use crate::register_model::physical_model::{FLOAT64, GPR64, VECTOR128};
use crate::register_model::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT, AARCH64_DARWIN_CALL,
    AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT,
    aarch64_aapcs64_normalized_foreign_call_keys, aarch64_aapcs64_register_call_keys,
    aarch64_aapcs64_register_unit_call_keys, aarch64_darwin_normalized_foreign_call_keys,
    aarch64_darwin_register_call_keys, aarch64_darwin_register_unit_call_keys,
    aarch64_register_aggregate_call_keys, aarch64_register_aggregate_return_keys, call_keys,
    canonical_aarch64_physical_register_model_identity, float_scalar_calls, indirect_results,
    mixed_calls, validated_aarch64_physical_register_model,
};
use crate::{
    aarch64_aapcs64_mixed_unit_call_keys, aarch64_darwin_mixed_unit_call_keys,
    aarch64_float_scalar_call_keys, aarch64_float_scalar_return_keys,
    aarch64_indirect_aggregate_call_keys, aarch64_mixed_aggregate_call_keys,
};
use register_model::{
    ConstraintCatalogBuilder, PreservationConvention, RegisterConstraintCatalog,
    RegisterConstraintKey, RegisterOperandAccess, RegisterOperandConstraint,
    ValidatedPhysicalRegisterModel, complement, finalize_register_constraints,
};
use target::Architecture;

#[derive(Clone, Copy)]
enum OperandRole {
    UseGpr64,
    DefGpr64,
    EarlyDefGpr64,
    UseVector128,
    DefVector128,
    EarlyDefVector128,
    UseFloat64,
    DefFloat64,
}

fn role_operands(roles: &[OperandRole]) -> Vec<RegisterOperandConstraint> {
    use OperandRole::*;
    roles
        .iter()
        .enumerate()
        .map(|(index, role)| {
            let operand = u16::try_from(index).expect("operand index fits u16");
            let (access, class, early_clobber) = match role {
                UseGpr64 => (RegisterOperandAccess::Use, GPR64, false),
                DefGpr64 => (RegisterOperandAccess::Def, GPR64, false),
                EarlyDefGpr64 => (RegisterOperandAccess::Def, GPR64, true),
                UseVector128 => (RegisterOperandAccess::Use, VECTOR128, false),
                DefVector128 => (RegisterOperandAccess::Def, VECTOR128, false),
                EarlyDefVector128 => (RegisterOperandAccess::Def, VECTOR128, true),
                UseFloat64 => (RegisterOperandAccess::Use, FLOAT64, false),
                DefFloat64 => (RegisterOperandAccess::Def, FLOAT64, false),
            };
            RegisterOperandConstraint {
                early_clobber,
                ..RegisterOperandConstraint::allocatable(operand, access, class)
            }
        })
        .collect()
}

fn use_then_early_clobber_gpr(operands: u16, inputs: u16) -> Vec<RegisterOperandConstraint> {
    (0..operands)
        .map(|operand| RegisterOperandConstraint {
            early_clobber: operand >= inputs,
            ..RegisterOperandConstraint::allocatable(
                operand,
                if operand < inputs {
                    RegisterOperandAccess::Use
                } else {
                    RegisterOperandAccess::Def
                },
                GPR64,
            )
        })
        .collect()
}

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

const PACKED_REG_BINARY_KEYS: &[RegisterConstraintKey] = &[
    AARCH64_PACKED_ADD_I16X8_REG,
    AARCH64_PACKED_SUB_I16X8_REG,
    AARCH64_PACKED_SHUFFLE_I16X8_REG,
    AARCH64_PACKED_ADD_U8X16_REG,
    AARCH64_PACKED_MIN_I16X8_REG,
    AARCH64_PACKED_CMPGT_I16X8_REG,
    AARCH64_PACKED_BIT_AND_I16X8_REG,
    AARCH64_PACKED_BIT_ANDNOT_I16X8_REG,
    AARCH64_PACKED_ADD_U32X4_REG,
    AARCH64_PACKED_BIT_XOR_U64X2_REG,
    AARCH64_PACKED_ABS_DIFF_I16X8_REG,
    AARCH64_PACKED_MUL_I16X8_REG,
    AARCH64_PACKED_TBL_U8X16_REG,
    AARCH64_PACKED_BIT_OR_U8X16_REG,
    AARCH64_PACKED_MUL_I32X4_REG,
    AARCH64_PACKED_SUB_I32X4_REG,
    AARCH64_PACKED_CMPEQ_U8X16_REG,
    AARCH64_PACKED_SUB_U8X16_REG,
    AARCH64_PACKED_MIN_U8X16_REG,
    AARCH64_PACKED_MAX_U8X16_REG,
    AARCH64_PACKED_CMPEQ_U32X4_REG,
    AARCH64_PACKED_CMPGT_I32X4_REG,
    AARCH64_PACKED_DIV_F32X4_REG,
    AARCH64_PACKED_ADD_F64X2_REG,
    AARCH64_PACKED_SUB_F64X2_REG,
    AARCH64_PACKED_MUL_F64X2_REG,
    AARCH64_PACKED_DIV_F64X2_REG,
    AARCH64_PACKED_MIN_F32X4_REG,
    AARCH64_PACKED_MAX_F32X4_REG,
    AARCH64_PACKED_MIN_F64X2_REG,
    AARCH64_PACKED_MAX_F64X2_REG,
    AARCH64_PACKED_CMPEQ_F32X4_REG,
    AARCH64_PACKED_CMPLT_F32X4_REG,
    AARCH64_PACKED_CMPLE_F32X4_REG,
    AARCH64_PACKED_CMPEQ_F64X2_REG,
    AARCH64_PACKED_CMPLT_F64X2_REG,
    AARCH64_PACKED_CMPLE_F64X2_REG,
    AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    AARCH64_PACKED_ADD_U64X2_REG,
    AARCH64_PACKED_SUB_U64X2_REG,
    AARCH64_PACKED_MAX_I16X8_REG,
    AARCH64_PACKED_CMPEQ_I16X8_REG,
    AARCH64_PACKED_SATURATING_ADD_U8X16_REG,
    AARCH64_PACKED_SATURATING_SUB_U8X16_REG,
    AARCH64_PACKED_SATURATING_ADD_I8X16_REG,
    AARCH64_PACKED_SATURATING_SUB_I8X16_REG,
    AARCH64_PACKED_SATURATING_ADD_I16X8_REG,
    AARCH64_PACKED_SATURATING_SUB_I16X8_REG,
    AARCH64_PACKED_SATURATING_ADD_U16X8_REG,
    AARCH64_PACKED_SATURATING_SUB_U16X8_REG,
    AARCH64_PACKED_MIN_I8X16_REG,
    AARCH64_PACKED_MAX_I8X16_REG,
    AARCH64_PACKED_MIN_U16X8_REG,
    AARCH64_PACKED_MAX_U16X8_REG,
    AARCH64_PACKED_MIN_I32X4_REG,
    AARCH64_PACKED_MAX_I32X4_REG,
    AARCH64_PACKED_MIN_U32X4_REG,
    AARCH64_PACKED_MAX_U32X4_REG,
    AARCH64_PACKED_AVG_U8X16_REG,
    AARCH64_PACKED_AVG_U16X8_REG,
    AARCH64_PACKED_CMPEQ_U64X2_REG,
    AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
    AARCH64_PACKED_CMPGT_I64X2_REG,
    AARCH64_PACKED_CMPGT_I8X16_REG,
    AARCH64_PACKED_BIT_AND_U8X16_REG,
    AARCH64_PACKED_BIT_AND_U32X4_REG,
    AARCH64_PACKED_BIT_ANDNOT_U32X4_REG,
    AARCH64_PACKED_BIT_XOR_U32X4_REG,
    AARCH64_PACKED_BIT_OR_U32X4_REG,
    AARCH64_PACKED_SHIFT_LANES_I16X8_REG,
];

const PACKED_REG_UNARY_KEYS: &[RegisterConstraintKey] = &[
    AARCH64_PACKED_SHIFT_RIGHT_I16X8_REG,
    AARCH64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    AARCH64_PACKED_ABS_I16X8_REG,
    AARCH64_PACKED_ABS_I8X16_REG,
    AARCH64_PACKED_ABS_I32X4_REG,
    AARCH64_PACKED_SQRT_F32X4_REG,
    AARCH64_PACKED_NEG_F32X4_REG,
    AARCH64_PACKED_SQRT_F64X2_REG,
    AARCH64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
    AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
    AARCH64_PACKED_SHIFT_LEFT_I16X8_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
    AARCH64_PACKED_SHIFT_LEFT_U64X2_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
    AARCH64_PACKED_SHIFT_RIGHT_I32X4_REG,
    AARCH64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
    AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
    AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
    AARCH64_PACKED_SHIFT_LEFT_U32X4_REG,
    AARCH64_PACKED_COPY_128_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
];

const CLMUL_SCRATCH: &[&str] = &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"];
const ARG_REGS: &[&str] = &[
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
];
const RET_REGS: &[&str] = &["x0", "x1"];

pub fn aarch64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> RegisterConstraintCatalog {
    use OperandRole::*;
    let physical = model.model();
    assert_eq!(physical.architecture, Architecture::Aarch64);

    let builder = ConstraintCatalogBuilder::new(physical);
    let call_defs = builder.units(&["x30", "pc"]);
    let nzcv_units = builder.units(&["nzcv"]);
    let pc_units = builder.units(&["pc"]);
    let sp_x30_units = builder.units(&["sp", "x30"]);
    let sp_pc_units = builder.units(&["sp", "pc"]);
    let all_units: Vec<_> = physical.units.iter().map(|unit| unit.id).collect();
    let common_fixed = builder.units(&["sp", "xzr", "fpcr", "fpsr", "pc"]);
    let aapcs = builder.convention("aapcs64");
    let darwin = builder.convention("darwin-aapcs64");

    let return_row = |key, operands| {
        ConstraintCatalogBuilder::row(
            key,
            operands,
            sp_x30_units.clone(),
            pc_units.clone(),
            Vec::new(),
        )
    };
    let register_call_row =
        |key, convention: &PreservationConvention, args: &[&str], defs: &[&str]| {
            ConstraintCatalogBuilder::row(
                key,
                builder.fixed_list(args, defs),
                sp_pc_units.clone(),
                call_defs.clone(),
                builder.call_clobbers(convention, &call_defs, defs),
            )
        };

    let mut constraints = vec![
        register_call_row(AARCH64_AAPCS64_CALL, aapcs, &ARG_REGS[..8], &["x0"]),
        register_call_row(AARCH64_DARWIN_CALL, darwin, &ARG_REGS[..8], &["x0"]),
        return_row(
            AARCH64_AAPCS64_RETURN,
            vec![builder.fixed(0, RegisterOperandAccess::Use, "x0")],
        ),
        return_row(
            AARCH64_DARWIN_RETURN,
            vec![builder.fixed(0, RegisterOperandAccess::Use, "x0")],
        ),
        ConstraintCatalogBuilder::row(
            AARCH64_LINUX_SYSTEM_CALL,
            ["x8", "x0", "x1", "x2", "x3", "x4", "x5"]
                .into_iter()
                .enumerate()
                .map(|(operand, name)| {
                    builder.fixed(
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
            pc_units.clone(),
            pc_units.clone(),
            nzcv_units.clone(),
        ),
        ConstraintCatalogBuilder::row(
            AARCH64_INLINE_ASSEMBLY_DEFAULT,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            complement(&all_units, &common_fixed, &[]),
        ),
        return_row(AARCH64_AAPCS64_RETURN_UNIT, Vec::new()),
        return_row(AARCH64_DARWIN_RETURN_UNIT, Vec::new()),
    ];

    register_model::push_constraint_row_groups! {
        constraints, builder, role_operands;
        // Control flow, scalar, memory, and flag-defining GPR rows.
        [AARCH64_CRASH, AARCH64_JUMP] => [], uses ["pc"], defs ["pc"];
        [AARCH64_CONDITIONAL_BRANCH] => [], uses ["nzcv", "pc"], defs ["pc"];
        [AARCH64_MEMORY_FENCE, AARCH64_CPU_PAUSE, AARCH64_ATOMIC_FENCE] => [];
        [AARCH64_PREFETCH_READ] => [UseGpr64];
        [AARCH64_MATERIALIZE_I64, AARCH64_BYTE_LITERAL_IMAGE_ADDRESS] => [DefGpr64];
        [AARCH64_MATERIALIZE_BOOLEAN] => [DefGpr64], uses ["nzcv"];
        [AARCH64_COPY_I64, AARCH64_EXTEND_INTEGER_WORD, AARCH64_ADD_I64_IMMEDIATE,
            AARCH64_SUBTRACT_I64_IMMEDIATE, AARCH64_LOAD64, AARCH64_LOAD8, AARCH64_LOAD16,
            AARCH64_LOAD32, AARCH64_ADDRESS_OFFSET, AARCH64_ACCESSOR_READ] => [UseGpr64, DefGpr64];
        [AARCH64_COUNT_ONES_U64, AARCH64_COUNT_ONES_U32] => [UseGpr64, DefGpr64], clobbers ["q31"];
        [AARCH64_COMPARE_I64_ZERO, AARCH64_COMPARE_I64_IMMEDIATE] => [UseGpr64], defs ["nzcv"];
        [AARCH64_COMPARE_I64] => [UseGpr64, UseGpr64], defs ["nzcv"];
        [AARCH64_ADD_I64, AARCH64_SUBTRACT_I64, AARCH64_LOAD8_INDEXED,
            AARCH64_SCALED_INDEXED_LOAD, AARCH64_LOAD_INDEXED, AARCH64_DIVIDE_I64,
            AARCH64_DIVIDE_U64, AARCH64_MULTIPLY_I64, AARCH64_SHIFT_I64]
            => [UseGpr64, UseGpr64, DefGpr64];
        [AARCH64_REMAINDER_I64, AARCH64_REMAINDER_U64] => [UseGpr64, UseGpr64, EarlyDefGpr64];
        [AARCH64_SATURATING_SUBTRACT_UNSIGNED, AARCH64_SATURATING_ADD_U64]
            => [UseGpr64, UseGpr64, DefGpr64], defs ["nzcv"];
        [AARCH64_SATURATING_ADD_CLAMPED, AARCH64_SATURATING_SUBTRACT_CLAMPED,
            AARCH64_SATURATING_DIVIDE_SIGNED, AARCH64_SATURATING_MULTIPLY_CLAMPED,
            AARCH64_SATURATING_MULTIPLY_U64]
            => [UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64], defs ["nzcv"];
        [AARCH64_STORE, AARCH64_ACCESSOR_WRITE, AARCH64_ATOMIC_STORE] => [UseGpr64, UseGpr64];
        [AARCH64_STORE_INDEXED, AARCH64_STORE64_PAIR] => [UseGpr64; 3];
        [AARCH64_LOAD_PACKED] => [UseGpr64, EarlyDefGpr64, EarlyDefGpr64];
        [AARCH64_STORE_PACKED] => [UseGpr64, UseGpr64, EarlyDefGpr64];
        [AARCH64_SELECT_I64] => [UseGpr64, UseGpr64, DefGpr64], uses ["nzcv"];
        [AARCH64_CONDITIONAL_COMPARE_I64] => [UseGpr64, UseGpr64], uses ["nzcv"], defs ["nzcv"];
        [AARCH64_CONDITIONAL_COMPARE_I64_IMMEDIATE] => [UseGpr64], uses ["nzcv"], defs ["nzcv"];
        [AARCH64_BRANCH_IF_ZERO] => [UseGpr64], uses ["pc"], defs ["pc"];
        [AARCH64_MULTIPLY_ADD_I64] => [UseGpr64, UseGpr64, UseGpr64, DefGpr64];
        [AARCH64_CPU_FEATURE_PROBE] => [DefGpr64], uses ["sp"];
        [AARCH64_SYSTEM_REGISTER_READ] => [DefGpr64], clobbers ["x9", "x15"];
        [AARCH64_SYSTEM_REGISTER_WRITE] => [UseGpr64], clobbers ["x9", "x10", "x11", "x15"];
        [AARCH64_SAVE_FLOATING_CONTROL] => [], uses ["sp", "fpcr"], clobbers ["x9", "x16"];
        [AARCH64_RESTORE_FLOATING_CONTROL]
            => [], uses ["sp", "fpcr"], defs ["fpcr"], clobbers ["x9", "x16"];
        // Frame-relative load/store rows.
        [AARCH64_LOAD8_FRAME, AARCH64_LOAD16_FRAME, AARCH64_LOAD32_FRAME,
            AARCH64_LOAD64_FRAME, AARCH64_FRAME_ADDRESS] => [DefGpr64], uses ["sp"];
        [AARCH64_STORE64, AARCH64_STORE8_FRAME, AARCH64_STORE16_FRAME, AARCH64_STORE32_FRAME]
            => [UseGpr64, EarlyDefGpr64], uses ["sp"];
        [AARCH64_PACKED_LOAD_128_FRAME] => [DefVector128, DefGpr64], uses ["sp"];
        [AARCH64_PACKED_STORE_128_FRAME] => [UseVector128, DefGpr64], uses ["sp"];
        [AARCH64_PACKED_LOAD_128_FRAME_PAIR] => [DefVector128, DefVector128, DefGpr64], uses ["sp"];
        [AARCH64_PACKED_STORE_128_FRAME_PAIR]
            => [UseVector128, UseVector128, DefGpr64], uses ["sp"];
        [AARCH64_LOAD_FLOAT64_FRAME] => [DefFloat64, DefGpr64], uses ["sp"];
        [AARCH64_STORE_FLOAT64_FRAME] => [UseFloat64, DefGpr64], uses ["sp"];
        // Scalar float, IEEE, trapping, and atomic rows.
        [AARCH64_FLOAT32_TO_BITS, AARCH64_FLOAT64_TO_BITS] => [UseFloat64, DefGpr64];
        [AARCH64_BITS_TO_FLOAT32, AARCH64_BITS_TO_FLOAT64] => [UseGpr64, DefFloat64];
        [AARCH64_SCALAR_FLOAT_BINARY_REG]
            => [UseFloat64, UseFloat64, DefFloat64], uses ["fpcr"], clobbers ["nzcv"];
        [AARCH64_SCALAR_FLOAT_UNARY_REG] => [UseFloat64, DefFloat64], uses ["fpcr"];
        [AARCH64_SCALAR_FLOAT_COMPARE_REG]
            => [UseFloat64, UseFloat64, DefGpr64], uses ["fpcr"], clobbers ["nzcv"];
        [AARCH64_SCALAR_FLOAT_COMPARE_FLAGS] => [UseFloat64, UseFloat64], uses ["fpcr"], defs ["nzcv"];
        [AARCH64_IEEE_FLOAT_UNARY]
            => [UseGpr64, DefGpr64], uses ["fpcr"], clobbers ["q16", "q17", "q18"];
        [AARCH64_IEEE_FLOAT_ARITHMETIC]
            => [UseGpr64, UseGpr64, DefGpr64], uses ["fpcr"], clobbers ["q16", "q17", "q18"];
        [AARCH64_IEEE_FLOAT_TERNARY]
            => [UseGpr64, UseGpr64, UseGpr64, DefGpr64], uses ["fpcr"], clobbers ["q16", "q17", "q18"];
        [AARCH64_FLOAT_RESULT_TRAPPING] => [UseGpr64, DefGpr64], clobbers ["q16", "nzcv"];
        [AARCH64_FLOAT_RESULT_SATURATING]
            => [UseGpr64, UseGpr64, DefGpr64], clobbers ["q16", "q17", "nzcv"];
        [AARCH64_TRAPPING_CONVERT] => [UseGpr64, EarlyDefGpr64, EarlyDefGpr64], clobbers ["nzcv"];
        [AARCH64_TRAPPING_BINARY, AARCH64_TRAPPING_FIXED_PAIR, AARCH64_TRAPPING_SHIFT]
            => [UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64], clobbers ["nzcv"];
        [AARCH64_ATOMIC_LOAD] => [UseGpr64, EarlyDefGpr64];
        [AARCH64_ATOMIC_COMPARE_EXCHANGE_ONCE]
            => [UseGpr64, UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64], clobbers ["nzcv"];
        [AARCH64_ATOMIC_COMPARE_EXCHANGE_WIDE]
            => [UseGpr64, UseGpr64, UseGpr64, UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64],
            clobbers ["x16", "x17", "nzcv"];
        // Packed memory-to-memory rows.
        PACKED_3USE_Q01_KEYS => [UseGpr64; 3], clobbers ["q0", "q1"];
        [AARCH64_PACKED_MUL_HIGH_I16X8, AARCH64_PACKED_MUL_HIGH_U16X8,
            AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4] => [UseGpr64; 3], clobbers ["q0", "q1", "q2", "q3"];
        [AARCH64_PACKED_SHUFFLE_GENERAL_I16X8]
            => [UseGpr64, UseGpr64, UseGpr64, EarlyDefGpr64], clobbers ["q0", "q1", "q2"];
        [AARCH64_PACKED_MOVEMASK_U8X16, AARCH64_PACKED_MOVEMASK_U32X4,
            AARCH64_PACKED_MOVEMASK_U64X2] => [UseGpr64, UseGpr64, EarlyDefGpr64], clobbers ["q0", "q1"];
        [AARCH64_PACKED_UDOT_U8X16_TO_U32X4, AARCH64_PACKED_CLMUL_STEP_U64X2]
            => [UseGpr64; 3], clobbers ["q0", "q1", "q2"];
        [AARCH64_PACKED_FMA_F32X4, AARCH64_PACKED_BIT_SELECT_F32X4, AARCH64_PACKED_FMA_F64X2,
            AARCH64_PACKED_TABLE_LOOKUP_2_U8X16, AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4]
            => [UseGpr64; 4], clobbers ["q0", "q1", "q2"];
        [AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_NEON]
            => [UseGpr64; 4], clobbers ["q0", "q1", "q2", "q3", "q4"];
        [AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4]
            => [UseGpr64; 4], clobbers ["q0", "q1", "q2", "q3", "q4", "q5"];
        PACKED_2USE_Q0_KEYS => [UseGpr64; 2], clobbers ["q0"];
        [AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16, AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
            AARCH64_PACKED_SHUFFLE_U32X4] => [UseGpr64; 2], clobbers ["q0", "q1"];
        [AARCH64_PACKED_DEINTERLEAVE3_U8X16, AARCH64_PACKED_INTERLEAVE3_U8X16]
            => [UseGpr64; 2], clobbers ["q0", "q1", "q2"];
        [AARCH64_PACKED_DEINTERLEAVE4_U8X16, AARCH64_PACKED_INTERLEAVE4_U8X16,
            AARCH64_PACKED_INTERLEAVE4_U8X8] => [UseGpr64; 2], clobbers ["q0", "q1", "q2", "q3"];
        // Packed register-resident, float-vector, pair, and scalar-vector rows.
        [AARCH64_PACKED_LOAD_128, AARCH64_PACKED_LOAD_64_ZERO_EXTEND,
            AARCH64_PACKED_LOAD_32_ZERO_EXTEND, AARCH64_PACKED_FROM_GPR64_ZERO_EXTEND,
            AARCH64_PACKED_BROADCAST_GPR] => [UseGpr64, DefVector128];
        [AARCH64_PACKED_STORE_128, AARCH64_PACKED_STORE_64, AARCH64_PACKED_STORE_32]
            => [UseGpr64, UseVector128];
        [AARCH64_PACKED_LOAD32_INDEXED, AARCH64_PACKED_FROM_GPR64_PAIR]
            => [UseGpr64, UseGpr64, DefVector128];
        [AARCH64_PACKED_STORE32_INDEXED] => [UseGpr64, UseGpr64, UseVector128];
        [AARCH64_LOAD64_PAIR] => [UseGpr64, DefGpr64, DefGpr64];
        [AARCH64_PACKED_LOAD128_PAIR] => [UseGpr64, DefVector128, DefVector128];
        [AARCH64_PACKED_STORE128_PAIR] => [UseGpr64, UseVector128, UseVector128];
        [AARCH64_PACKED_MATERIALIZE_ZERO] => [DefVector128];
        [AARCH64_PACKED_TO_GPR64, AARCH64_PACKED_HIGH_TO_GPR64] => [UseVector128, DefGpr64];
        [AARCH64_FLOAT64_TO_VECTOR128] => [UseFloat64, DefVector128];
        [AARCH64_VECTOR128_TO_FLOAT64] => [UseVector128, DefFloat64];
        [AARCH64_COPY_FLOAT64] => [UseFloat64, DefFloat64];
        [AARCH64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE] => [DefFloat64];
        PACKED_REG_BINARY_KEYS => [UseVector128, UseVector128, DefVector128];
        PACKED_REG_UNARY_KEYS => [UseVector128, DefVector128];
        [AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG, AARCH64_PACKED_CONCAT_U8X8_REG,
            AARCH64_PACKED_SHUFFLE_GENERAL_I16X8_REG] => [UseVector128, UseVector128, EarlyDefVector128];
        [AARCH64_PACKED_BIT_SELECT_F32X4_REG, AARCH64_PACKED_BIT_SELECT_I16X8_REG]
            => [UseVector128, UseVector128, UseVector128, DefVector128];
        [AARCH64_PACKED_ADD_F32X4_REG, AARCH64_PACKED_SUB_F32X4_REG, AARCH64_PACKED_MUL_F32X4_REG]
            => [UseVector128, UseVector128, DefVector128], uses ["fpcr"];
        [AARCH64_PACKED_SHUFFLE_U32X4_REG] => [UseVector128, EarlyDefVector128];
        // Packed register-resident rows with vector/GPR scratch clobbers.
        [AARCH64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS]
            => [UseGpr64, EarlyDefVector128, EarlyDefVector128, EarlyDefVector128],
            clobbers ["q28", "q29", "q30"];
        [AARCH64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS]
            => [UseGpr64, EarlyDefVector128, EarlyDefVector128, EarlyDefVector128, EarlyDefVector128],
            clobbers ["q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM]
            => [UseGpr64, UseVector128, UseVector128, UseVector128],
            clobbers ["q27", "q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM, AARCH64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM]
            => [UseGpr64, UseVector128, UseVector128, UseVector128, UseVector128],
            clobbers ["q27", "q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG, AARCH64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
            AARCH64_PACKED_FMA_F32X4_REG, AARCH64_PACKED_FMA_F64X2_REG,
            AARCH64_PACKED_MUL_ADD_I16X8_REG]
            => [UseVector128, UseVector128, UseVector128, DefVector128],
            clobbers ["q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON]
            => [UseVector128, UseVector128, UseVector128, DefVector128],
            clobbers ["q27", "q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4_REG]
            => [UseVector128, UseVector128, UseVector128, DefVector128],
            clobbers ["q26", "q27", "q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_CONVERT_F16X4_F32X4_REG] => [UseVector128, DefVector128], clobbers ["x9"];
        [AARCH64_PACKED_CONVERT_F16X8_F32X8_REG]
            => [UseVector128, DefVector128, DefVector128], clobbers ["x9"];
        [AARCH64_PACKED_TBL_U8X16_RAW_REG]
            => [UseVector128, UseVector128, DefVector128], clobbers ["q29", "q30", "q31"];
        [AARCH64_PACKED_REDUCE_INT_REG] => [UseVector128, DefGpr64], clobbers ["q31"];
        // Single 16-byte non-temporal store (`mov d(scratch), v(src).d[1]; stnp d(src), d(scratch), [base, #off]`).
        // Reserves both `q30` and `q31` so `scratch` is guaranteed distinct from `src` even when `src == v31`.
        [AARCH64_PACKED_STORE_128_STREAMING] => [UseGpr64, UseVector128], clobbers ["q30", "q31"];
        [AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG]
            => [UseVector128, UseVector128, DefVector128], clobbers ["q30", "q31"];
        [AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG, AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG]
            => [UseVector128, DefVector128], clobbers ["q30", "q31"];
        [AARCH64_PACKED_MOVEMASK_U8X16_REG, AARCH64_PACKED_MOVEMASK_U32X4_REG,
            AARCH64_PACKED_MOVEMASK_U64X2_REG] => [UseVector128, DefGpr64], clobbers ["q30", "q31"];
        [AARCH64_PACKED_MUL_HIGH_I16X8_REG, AARCH64_PACKED_MUL_HIGH_U16X8_REG,
            AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG]
            => [UseVector128, UseVector128, DefVector128], clobbers ["q28", "q29", "q30", "q31"];
        [AARCH64_PACKED_CLMUL_STEP_U64X2_REG]
            => [UseVector128, UseVector128, EarlyDefVector128], clobbers CLMUL_SCRATCH;
        [AARCH64_PACKED_CLMUL_XOR_U64X2_REG]
            => [UseVector128, UseVector128, UseVector128, EarlyDefVector128], clobbers CLMUL_SCRATCH;
        // Hosted syscall rows.
        [AARCH64_HOSTED_WRITE_BYTE_I32]
            => [UseGpr64], uses ["sp", "pc"], clobbers ["x0", "x1", "x2", "x8", "nzcv"];
        [AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32]
            => [UseGpr64], uses ["sp", "pc"], clobbers ["x0", "x1", "x2", "x16", "nzcv"];
        [AARCH64_HOSTED_EXIT_PROCESS_I32]
            => [UseGpr64], uses ["pc"], clobbers ["x0", "x8", "nzcv"];
        [AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32]
            => [UseGpr64], uses ["pc"], clobbers ["x0", "x16", "nzcv"];
    }

    // Atomic fixed-operand rows.
    for (key, uses, defs, clobbers) in [
        (
            AARCH64_ATOMIC_UPDATE,
            &["x9", "x10"][..],
            &["x11"][..],
            &["x16", "x17"][..],
        ),
        (
            AARCH64_ATOMIC_COMPARE_EXCHANGE,
            &["x9", "x10", "x11"],
            &["x12"],
            &["x16", "x17", "nzcv"],
        ),
    ] {
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            builder.fixed_list(uses, defs),
            Vec::new(),
            Vec::new(),
            builder.units(clobbers),
        ));
    }

    // Bulk byte and encoded-scalar rows.
    for (key, operands, input_count) in [
        (AARCH64_STREAMING_COPY, 5, 3),
        (AARCH64_COPY_BYTES, 5, 3),
        (AARCH64_ZERO_BYTES, 3, 2),
        (AARCH64_LOAD_ENCODED_SCALAR, 6, 2),
        (AARCH64_STORE_ENCODED_SCALAR, 6, 3),
        (AARCH64_SCAN_BYTE_SEQUENCE, 5, 2),
        (AARCH64_COMPARE_BYTE_SEQUENCES, 8, 4),
    ] {
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            use_then_early_clobber_gpr(operands, input_count),
            Vec::new(),
            Vec::new(),
            nzcv_units.clone(),
        ));
    }
    constraints.push(ConstraintCatalogBuilder::row(
        AARCH64_VECTOR_COPY_BYTES,
        use_then_early_clobber_gpr(5, 3),
        Vec::new(),
        Vec::new(),
        builder.units(&["nzcv", "q0", "q1", "q2", "q3"]),
    ));

    // The first eight placements are shared with ordinary AAPCS64. Private
    // direct calls skip the indirect-result register and stop before IP0.
    for (convention, call_keys, unit_keys) in [
        (
            aapcs,
            aarch64_aapcs64_register_call_keys(),
            aarch64_aapcs64_register_unit_call_keys(),
        ),
        (
            darwin,
            aarch64_darwin_register_call_keys(),
            aarch64_darwin_register_unit_call_keys(),
        ),
    ] {
        for (arity, key) in call_keys.into_iter().enumerate() {
            constraints.push(register_call_row(
                key,
                convention,
                &ARG_REGS[..arity],
                &["x0"],
            ));
        }
        for (arity, unit_key) in unit_keys.into_iter().enumerate() {
            constraints.push(register_call_row(
                unit_key,
                convention,
                &ARG_REGS[..arity],
                &[],
            ));
        }
    }
    for is_darwin in [false, true] {
        let convention = if is_darwin { darwin } else { aapcs };
        for (key, arity, result_count) in call_keys::register_aggregate_call_shapes(is_darwin) {
            constraints.push(register_call_row(
                key,
                convention,
                &ARG_REGS[..arity],
                &RET_REGS[..result_count],
            ));
        }
        for (index, key) in aarch64_register_aggregate_return_keys(is_darwin)
            .into_iter()
            .enumerate()
        {
            constraints.push(return_row(
                key,
                builder.fixed_list(&RET_REGS[..index + 1], &[]),
            ));
        }
    }
    mixed_calls::append_constraints(&mut constraints, model);
    mixed_calls::append_normalized_foreign_constraints(&mut constraints, model);
    super::system_calls::append_constraints(&mut constraints, model);
    float_scalar_calls::append_constraints(&mut constraints, model);
    indirect_results::append_constraints(&mut constraints, model);
    super::vector_calls::append_constraints(&mut constraints, model);

    finalize_register_constraints(&mut constraints);
    let mut required = AARCH64_REQUIRED_REGISTER_CONSTRAINTS.to_vec();
    for keys in [
        aarch64_aapcs64_register_call_keys(),
        aarch64_darwin_register_call_keys(),
        aarch64_aapcs64_register_unit_call_keys(),
        aarch64_darwin_register_unit_call_keys(),
        aarch64_aapcs64_mixed_unit_call_keys(),
        aarch64_darwin_mixed_unit_call_keys(),
        aarch64_aapcs64_normalized_foreign_call_keys(),
        aarch64_darwin_normalized_foreign_call_keys(),
        super::system_calls::aarch64_linux_system_call_keys(),
    ] {
        required.extend(keys);
    }
    for is_darwin in [false, true] {
        required.extend(aarch64_float_scalar_call_keys(is_darwin));
        required.extend(aarch64_float_scalar_return_keys(is_darwin));
        required.extend(aarch64_indirect_aggregate_call_keys(is_darwin));
        required.extend(aarch64_register_aggregate_call_keys(is_darwin));
        required.extend(aarch64_mixed_aggregate_call_keys(is_darwin));
        required.extend(aarch64_register_aggregate_return_keys(is_darwin));
        required.extend(super::vector_calls::aarch64_vector128_unit_call_keys(
            is_darwin,
        ));
        required.extend(super::vector_calls::aarch64_vector128_scalar_call_keys(
            is_darwin,
        ));
        required.extend(super::vector_calls::aarch64_vector128_aggregate_call_keys(
            is_darwin,
        ));
        required.push(super::vector_calls::aarch64_vector128_return_key(is_darwin));
    }
    if !required.is_sorted() {
        required.sort_unstable();
    }
    RegisterConstraintCatalog {
        architecture: Architecture::Aarch64,
        required,
        constraints,
    }
}

register_model::isa_register_constraint_catalog_plumbing! {
    error: Aarch64RegisterConstraintCatalogValidationError,
    semantic_variant: TargetSemantics,
    label: "AArch64",
    architecture: Architecture::Aarch64,
    validated_model: validated_aarch64_physical_register_model,
    canonical_identity: canonical_aarch64_physical_register_model_identity,
    build: aarch64_register_constraint_catalog,
    prepare: prepare_aarch64_register_constraint_catalog,
    canonical: canonical_aarch64_register_constraint_catalog,
    validate: validate_aarch64_register_constraint_catalog,
    catalog_for: aarch64_register_constraint_catalog_for,
}
