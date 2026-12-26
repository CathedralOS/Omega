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
    PreparedRegisterConstraintCatalog, PreservationConvention, RegisterConstraintCatalog,
    RegisterConstraintCatalogValidationError, RegisterConstraintId, RegisterConstraintKey,
    RegisterInstructionConstraint, RegisterOperandAccess, RegisterOperandConstraint,
    ValidatedPhysicalRegisterModel, complement, sorted_units, validate_register_constraint_catalog,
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

pub fn aarch64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> RegisterConstraintCatalog {
    use OperandRole::{
        DefFloat64, DefGpr64, DefVector128, EarlyDefGpr64, EarlyDefVector128, UseFloat64, UseGpr64,
        UseVector128,
    };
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
    let build_operands = |roles: &[OperandRole]| -> Vec<RegisterOperandConstraint> {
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
                    ..allocatable(operand, access, class)
                }
            })
            .collect()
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
            .map(|operand| RegisterOperandConstraint {
                early_clobber: operand >= inputs,
                ..allocatable(
                    operand,
                    if operand < inputs {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    },
                    GPR64,
                )
            })
            .collect::<Vec<_>>()
    };

    let call_defs = units(&["x30", "pc"]);
    let nzcv_units = units(&["nzcv"]);
    let pc_units = units(&["pc"]);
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
    let instruction_row = |key: RegisterConstraintKey, operands: Vec<RegisterOperandConstraint>| {
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        }
    };
    let nzcv_clobbering_row = |key, operands| RegisterInstructionConstraint {
        clobbers: nzcv_units.clone(),
        ..instruction_row(key, operands)
    };
    let return_row = |key, operands| RegisterInstructionConstraint {
        implicit_uses: sp_x30_units.clone(),
        implicit_defs: pc_units.clone(),
        ..instruction_row(key, operands)
    };
    let jump_row = |key, operands| RegisterInstructionConstraint {
        implicit_uses: pc_units.clone(),
        implicit_defs: pc_units.clone(),
        ..instruction_row(key, operands)
    };
    let call_row =
        |key, operands, convention: &PreservationConvention| RegisterInstructionConstraint {
            implicit_uses: sp_pc_units.clone(),
            implicit_defs: call_defs.clone(),
            clobbers: if std::ptr::eq(convention, aapcs) {
                aapcs_x0_clobbers.clone()
            } else if std::ptr::eq(convention, darwin) {
                darwin_x0_clobbers.clone()
            } else {
                call_clobbers(convention, &["x0"])
            },
            ..instruction_row(key, operands)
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
        call_row(AARCH64_AAPCS64_CALL, call_operands(), aapcs),
        call_row(AARCH64_DARWIN_CALL, call_operands(), darwin),
        return_row(
            AARCH64_AAPCS64_RETURN,
            vec![fixed(0, RegisterOperandAccess::Use, "x0")],
        ),
        return_row(
            AARCH64_DARWIN_RETURN,
            vec![fixed(0, RegisterOperandAccess::Use, "x0")],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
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
            id: RegisterConstraintId(0),
            key: AARCH64_INLINE_ASSEMBLY_DEFAULT,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: complement(&all_units, &common_fixed, &[]),
        },
        return_row(AARCH64_AAPCS64_RETURN_UNIT, Vec::new()),
        return_row(AARCH64_DARWIN_RETURN_UNIT, Vec::new()),
        jump_row(AARCH64_CRASH, Vec::new()),
        jump_row(AARCH64_JUMP, Vec::new()),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key: AARCH64_CONDITIONAL_BRANCH,
            operands: Vec::new(),
            implicit_uses: units(&["nzcv", "pc"]),
            implicit_defs: units(&["pc"]),
            clobbers: Vec::new(),
        },
    ];
    let mut push_group = |keys: &[RegisterConstraintKey],
                          roles: &[OperandRole],
                          implicit_uses: &[&str],
                          implicit_defs: &[&str],
                          clobbers: &[&str]| {
        let operands = build_operands(roles);
        let implicit_uses = units(implicit_uses);
        let implicit_defs = units(implicit_defs);
        let clobbers = units(clobbers);
        for &key in keys {
            constraints.push(RegisterInstructionConstraint {
                id: RegisterConstraintId(0),
                key,
                operands: operands.clone(),
                implicit_uses: implicit_uses.clone(),
                implicit_defs: implicit_defs.clone(),
                clobbers: clobbers.clone(),
            });
        }
    };

    // Scalar, memory, and flag-defining GPR rows.
    push_group(
        &[
            AARCH64_MEMORY_FENCE,
            AARCH64_CPU_PAUSE,
            AARCH64_ATOMIC_FENCE,
        ],
        &[],
        &[],
        &[],
        &[],
    );
    push_group(&[AARCH64_PREFETCH_READ], &[UseGpr64], &[], &[], &[]);
    push_group(
        &[AARCH64_MATERIALIZE_I64, AARCH64_BYTE_LITERAL_IMAGE_ADDRESS],
        &[DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_MATERIALIZE_BOOLEAN],
        &[DefGpr64],
        &["nzcv"],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_COPY_I64,
            AARCH64_EXTEND_INTEGER_WORD,
            AARCH64_ADD_I64_IMMEDIATE,
            AARCH64_SUBTRACT_I64_IMMEDIATE,
            AARCH64_LOAD64,
            AARCH64_LOAD8,
            AARCH64_LOAD16,
            AARCH64_LOAD32,
            AARCH64_ADDRESS_OFFSET,
            AARCH64_ACCESSOR_READ,
        ],
        &[UseGpr64, DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_COUNT_ONES_U64, AARCH64_COUNT_ONES_U32],
        &[UseGpr64, DefGpr64],
        &[],
        &[],
        &["q31"],
    );
    push_group(
        &[AARCH64_COMPARE_I64_ZERO, AARCH64_COMPARE_I64_IMMEDIATE],
        &[UseGpr64],
        &[],
        &["nzcv"],
        &[],
    );
    push_group(
        &[AARCH64_COMPARE_I64],
        &[UseGpr64, UseGpr64],
        &[],
        &["nzcv"],
        &[],
    );
    push_group(
        &[
            AARCH64_ADD_I64,
            AARCH64_SUBTRACT_I64,
            AARCH64_LOAD8_INDEXED,
            AARCH64_SCALED_INDEXED_LOAD,
            AARCH64_LOAD_INDEXED,
            AARCH64_DIVIDE_I64,
            AARCH64_DIVIDE_U64,
            AARCH64_MULTIPLY_I64,
            AARCH64_SHIFT_I64,
        ],
        &[UseGpr64, UseGpr64, DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_REMAINDER_I64, AARCH64_REMAINDER_U64],
        &[UseGpr64, UseGpr64, EarlyDefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_SATURATING_SUBTRACT_UNSIGNED,
            AARCH64_SATURATING_ADD_U64,
        ],
        &[UseGpr64, UseGpr64, DefGpr64],
        &[],
        &["nzcv"],
        &[],
    );
    push_group(
        &[
            AARCH64_SATURATING_ADD_CLAMPED,
            AARCH64_SATURATING_SUBTRACT_CLAMPED,
            AARCH64_SATURATING_DIVIDE_SIGNED,
            AARCH64_SATURATING_MULTIPLY_CLAMPED,
            AARCH64_SATURATING_MULTIPLY_U64,
        ],
        &[UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64],
        &[],
        &["nzcv"],
        &[],
    );
    push_group(
        &[AARCH64_STORE, AARCH64_ACCESSOR_WRITE],
        &[UseGpr64, UseGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_STORE_INDEXED],
        &[UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_LOAD_PACKED],
        &[UseGpr64, EarlyDefGpr64, EarlyDefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_STORE_PACKED],
        &[UseGpr64, UseGpr64, EarlyDefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_SELECT_I64],
        &[UseGpr64, UseGpr64, DefGpr64],
        &["nzcv"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_CONDITIONAL_COMPARE_I64],
        &[UseGpr64, UseGpr64],
        &["nzcv"],
        &["nzcv"],
        &[],
    );
    push_group(
        &[AARCH64_CONDITIONAL_COMPARE_I64_IMMEDIATE],
        &[UseGpr64],
        &["nzcv"],
        &["nzcv"],
        &[],
    );
    push_group(
        &[AARCH64_BRANCH_IF_ZERO],
        &[UseGpr64],
        &["pc"],
        &["pc"],
        &[],
    );
    push_group(
        &[AARCH64_MULTIPLY_ADD_I64],
        &[UseGpr64, UseGpr64, UseGpr64, DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(&[AARCH64_CPU_FEATURE_PROBE], &[DefGpr64], &["sp"], &[], &[]);
    push_group(
        &[AARCH64_SYSTEM_REGISTER_READ],
        &[DefGpr64],
        &[],
        &[],
        &["x9", "x15"],
    );
    push_group(
        &[AARCH64_SYSTEM_REGISTER_WRITE],
        &[UseGpr64],
        &[],
        &[],
        &["x9", "x10", "x11", "x15"],
    );
    push_group(
        &[AARCH64_SAVE_FLOATING_CONTROL],
        &[],
        &["sp", "fpcr"],
        &[],
        &["x9", "x16"],
    );
    push_group(
        &[AARCH64_RESTORE_FLOATING_CONTROL],
        &[],
        &["sp", "fpcr"],
        &["fpcr"],
        &["x9", "x16"],
    );

    // Frame-relative load/store rows.
    push_group(
        &[
            AARCH64_LOAD8_FRAME,
            AARCH64_LOAD16_FRAME,
            AARCH64_LOAD32_FRAME,
            AARCH64_LOAD64_FRAME,
            AARCH64_FRAME_ADDRESS,
        ],
        &[DefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_STORE64,
            AARCH64_STORE8_FRAME,
            AARCH64_STORE16_FRAME,
            AARCH64_STORE32_FRAME,
        ],
        &[UseGpr64, EarlyDefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_LOAD_128_FRAME],
        &[DefVector128, DefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_STORE_128_FRAME],
        &[UseVector128, DefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_LOAD_128_FRAME_PAIR],
        &[DefVector128, DefVector128, DefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_STORE_128_FRAME_PAIR],
        &[UseVector128, UseVector128, DefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_LOAD_FLOAT64_FRAME],
        &[DefFloat64, DefGpr64],
        &["sp"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_STORE_FLOAT64_FRAME],
        &[UseFloat64, DefGpr64],
        &["sp"],
        &[],
        &[],
    );

    // Scalar float, IEEE, and trapping rows.
    push_group(
        &[AARCH64_FLOAT32_TO_BITS, AARCH64_FLOAT64_TO_BITS],
        &[UseFloat64, DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_BITS_TO_FLOAT32, AARCH64_BITS_TO_FLOAT64],
        &[UseGpr64, DefFloat64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_SCALAR_FLOAT_BINARY_REG],
        &[UseFloat64, UseFloat64, DefFloat64],
        &["fpcr"],
        &[],
        &["nzcv"],
    );
    push_group(
        &[AARCH64_SCALAR_FLOAT_UNARY_REG],
        &[UseFloat64, DefFloat64],
        &["fpcr"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_SCALAR_FLOAT_COMPARE_REG],
        &[UseFloat64, UseFloat64, DefGpr64],
        &["fpcr"],
        &[],
        &["nzcv"],
    );
    push_group(
        &[AARCH64_SCALAR_FLOAT_COMPARE_FLAGS],
        &[UseFloat64, UseFloat64],
        &["fpcr"],
        &["nzcv"],
        &[],
    );
    push_group(
        &[AARCH64_IEEE_FLOAT_UNARY],
        &[UseGpr64, DefGpr64],
        &["fpcr"],
        &[],
        &["q16", "q17", "q18"],
    );
    push_group(
        &[AARCH64_IEEE_FLOAT_ARITHMETIC],
        &[UseGpr64, UseGpr64, DefGpr64],
        &["fpcr"],
        &[],
        &["q16", "q17", "q18"],
    );
    push_group(
        &[AARCH64_IEEE_FLOAT_TERNARY],
        &[UseGpr64, UseGpr64, UseGpr64, DefGpr64],
        &["fpcr"],
        &[],
        &["q16", "q17", "q18"],
    );
    push_group(
        &[AARCH64_FLOAT_RESULT_TRAPPING],
        &[UseGpr64, DefGpr64],
        &[],
        &[],
        &["q16", "nzcv"],
    );
    push_group(
        &[AARCH64_FLOAT_RESULT_SATURATING],
        &[UseGpr64, UseGpr64, DefGpr64],
        &[],
        &[],
        &["q16", "q17", "nzcv"],
    );
    push_group(
        &[AARCH64_TRAPPING_CONVERT],
        &[UseGpr64, EarlyDefGpr64, EarlyDefGpr64],
        &[],
        &[],
        &["nzcv"],
    );
    push_group(
        &[
            AARCH64_TRAPPING_BINARY,
            AARCH64_TRAPPING_FIXED_PAIR,
            AARCH64_TRAPPING_SHIFT,
        ],
        &[UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64],
        &[],
        &[],
        &["nzcv"],
    );

    // Atomic rows.
    push_group(
        &[AARCH64_ATOMIC_LOAD],
        &[UseGpr64, EarlyDefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_ATOMIC_STORE],
        &[UseGpr64, UseGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_ATOMIC_COMPARE_EXCHANGE_ONCE],
        &[UseGpr64, UseGpr64, UseGpr64, EarlyDefGpr64, EarlyDefGpr64],
        &[],
        &[],
        &["nzcv"],
    );
    push_group(
        &[AARCH64_ATOMIC_COMPARE_EXCHANGE_WIDE],
        &[
            UseGpr64,
            UseGpr64,
            UseGpr64,
            UseGpr64,
            UseGpr64,
            EarlyDefGpr64,
            EarlyDefGpr64,
        ],
        &[],
        &[],
        &["x16", "x17", "nzcv"],
    );

    // Packed memory-to-memory rows.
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
    push_group(
        PACKED_3USE_Q01_KEYS,
        &[UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1"],
    );
    push_group(
        &[
            AARCH64_PACKED_MUL_HIGH_I16X8,
            AARCH64_PACKED_MUL_HIGH_U16X8,
            AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4,
        ],
        &[UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2", "q3"],
    );
    push_group(
        &[AARCH64_PACKED_SHUFFLE_GENERAL_I16X8],
        &[UseGpr64, UseGpr64, UseGpr64, EarlyDefGpr64],
        &[],
        &[],
        &["q0", "q1", "q2"],
    );
    push_group(
        &[
            AARCH64_PACKED_MOVEMASK_U8X16,
            AARCH64_PACKED_MOVEMASK_U32X4,
            AARCH64_PACKED_MOVEMASK_U64X2,
        ],
        &[UseGpr64, UseGpr64, EarlyDefGpr64],
        &[],
        &[],
        &["q0", "q1"],
    );
    push_group(
        &[
            AARCH64_PACKED_UDOT_U8X16_TO_U32X4,
            AARCH64_PACKED_CLMUL_STEP_U64X2,
        ],
        &[UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2"],
    );
    push_group(
        &[
            AARCH64_PACKED_FMA_F32X4,
            AARCH64_PACKED_BIT_SELECT_F32X4,
            AARCH64_PACKED_FMA_F64X2,
            AARCH64_PACKED_TABLE_LOOKUP_2_U8X16,
            AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4,
        ],
        &[UseGpr64, UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2"],
    );
    push_group(
        &[AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_NEON],
        &[UseGpr64, UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2", "q3", "q4"],
    );
    push_group(
        &[AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4],
        &[UseGpr64, UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2", "q3", "q4", "q5"],
    );
    push_group(
        PACKED_2USE_Q0_KEYS,
        &[UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0"],
    );
    push_group(
        &[
            AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16,
            AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
            AARCH64_PACKED_SHUFFLE_U32X4,
        ],
        &[UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1"],
    );
    push_group(
        &[
            AARCH64_PACKED_DEINTERLEAVE3_U8X16,
            AARCH64_PACKED_INTERLEAVE3_U8X16,
        ],
        &[UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2"],
    );
    push_group(
        &[
            AARCH64_PACKED_DEINTERLEAVE4_U8X16,
            AARCH64_PACKED_INTERLEAVE4_U8X16,
            AARCH64_PACKED_INTERLEAVE4_U8X8,
        ],
        &[UseGpr64, UseGpr64],
        &[],
        &[],
        &["q0", "q1", "q2", "q3"],
    );

    // Packed register-resident, float-vector, pair, and scalar-vector rows.
    push_group(
        &[
            AARCH64_PACKED_LOAD_128,
            AARCH64_PACKED_LOAD_64_ZERO_EXTEND,
            AARCH64_PACKED_LOAD_32_ZERO_EXTEND,
            AARCH64_PACKED_FROM_GPR64_ZERO_EXTEND,
            AARCH64_PACKED_BROADCAST_GPR,
        ],
        &[UseGpr64, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_PACKED_STORE_128,
            AARCH64_PACKED_STORE_64,
            AARCH64_PACKED_STORE_32,
        ],
        &[UseGpr64, UseVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_PACKED_LOAD32_INDEXED,
            AARCH64_PACKED_FROM_GPR64_PAIR,
        ],
        &[UseGpr64, UseGpr64, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_STORE32_INDEXED],
        &[UseGpr64, UseGpr64, UseVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_LOAD64_PAIR],
        &[UseGpr64, DefGpr64, DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_STORE64_PAIR],
        &[UseGpr64, UseGpr64, UseGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_LOAD128_PAIR],
        &[UseGpr64, DefVector128, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_STORE128_PAIR],
        &[UseGpr64, UseVector128, UseVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_MATERIALIZE_ZERO],
        &[DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_TO_GPR64, AARCH64_PACKED_HIGH_TO_GPR64],
        &[UseVector128, DefGpr64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_FLOAT64_TO_VECTOR128],
        &[UseFloat64, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_VECTOR128_TO_FLOAT64],
        &[UseVector128, DefFloat64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_COPY_FLOAT64],
        &[UseFloat64, DefFloat64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE],
        &[DefFloat64],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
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
        ],
        &[UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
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
        ],
        &[UseVector128, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG,
            AARCH64_PACKED_CONCAT_U8X8_REG,
            AARCH64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
        ],
        &[UseVector128, UseVector128, EarlyDefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_PACKED_BIT_SELECT_F32X4_REG,
            AARCH64_PACKED_BIT_SELECT_I16X8_REG,
        ],
        &[UseVector128, UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_PACKED_ADD_F32X4_REG,
            AARCH64_PACKED_SUB_F32X4_REG,
            AARCH64_PACKED_MUL_F32X4_REG,
        ],
        &[UseVector128, UseVector128, DefVector128],
        &["fpcr"],
        &[],
        &[],
    );
    push_group(
        &[AARCH64_PACKED_SHUFFLE_U32X4_REG],
        &[UseVector128, EarlyDefVector128],
        &[],
        &[],
        &[],
    );

    // Packed register-resident rows with vector/GPR scratch clobbers.
    const CLMUL_SCRATCH: &[&str] = &["q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23"];
    push_group(
        &[AARCH64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS],
        &[
            UseGpr64,
            EarlyDefVector128,
            EarlyDefVector128,
            EarlyDefVector128,
        ],
        &[],
        &[],
        &["q28", "q29", "q30"],
    );
    push_group(
        &[AARCH64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS],
        &[
            UseGpr64,
            EarlyDefVector128,
            EarlyDefVector128,
            EarlyDefVector128,
            EarlyDefVector128,
        ],
        &[],
        &[],
        &["q28", "q29", "q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM],
        &[UseGpr64, UseVector128, UseVector128, UseVector128],
        &[],
        &[],
        &["q27", "q28", "q29", "q30", "q31"],
    );
    push_group(
        &[
            AARCH64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
            AARCH64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
        ],
        &[
            UseGpr64,
            UseVector128,
            UseVector128,
            UseVector128,
            UseVector128,
        ],
        &[],
        &[],
        &["q27", "q28", "q29", "q30", "q31"],
    );
    push_group(
        &[
            AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
            AARCH64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
            AARCH64_PACKED_FMA_F32X4_REG,
            AARCH64_PACKED_FMA_F64X2_REG,
            AARCH64_PACKED_MUL_ADD_I16X8_REG,
        ],
        &[UseVector128, UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &["q28", "q29", "q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON],
        &[UseVector128, UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &["q27", "q28", "q29", "q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4_REG],
        &[UseVector128, UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &["q26", "q27", "q28", "q29", "q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_CONVERT_F16X4_F32X4_REG],
        &[UseVector128, DefVector128],
        &[],
        &[],
        &["x9"],
    );
    push_group(
        &[AARCH64_PACKED_CONVERT_F16X8_F32X8_REG],
        &[UseVector128, DefVector128, DefVector128],
        &[],
        &[],
        &["x9"],
    );
    push_group(
        &[AARCH64_PACKED_TBL_U8X16_RAW_REG],
        &[UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &["q29", "q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_REDUCE_INT_REG],
        &[UseVector128, DefGpr64],
        &[],
        &[],
        &["q31"],
    );
    // Single 16-byte non-temporal store (`mov d(scratch), v(src).d[1]; stnp d(src), d(scratch), [base, #off]`).
    // Reserves both `q30` and `q31` so `scratch` is guaranteed distinct from `src` even when `src == v31`.
    push_group(
        &[AARCH64_PACKED_STORE_128_STREAMING],
        &[UseGpr64, UseVector128],
        &[],
        &[],
        &["q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_SHIFT_LANES_I16X8_REG],
        &[UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &[],
    );
    push_group(
        &[
            AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
        ],
        &[UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &["q30", "q31"],
    );
    push_group(
        &[
            AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
            AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
        ],
        &[UseVector128, DefVector128],
        &[],
        &[],
        &["q30", "q31"],
    );
    push_group(
        &[
            AARCH64_PACKED_MOVEMASK_U8X16_REG,
            AARCH64_PACKED_MOVEMASK_U32X4_REG,
            AARCH64_PACKED_MOVEMASK_U64X2_REG,
        ],
        &[UseVector128, DefGpr64],
        &[],
        &[],
        &["q30", "q31"],
    );
    push_group(
        &[
            AARCH64_PACKED_MUL_HIGH_I16X8_REG,
            AARCH64_PACKED_MUL_HIGH_U16X8_REG,
            AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
        ],
        &[UseVector128, UseVector128, DefVector128],
        &[],
        &[],
        &["q28", "q29", "q30", "q31"],
    );
    push_group(
        &[AARCH64_PACKED_CLMUL_STEP_U64X2_REG],
        &[UseVector128, UseVector128, EarlyDefVector128],
        &[],
        &[],
        CLMUL_SCRATCH,
    );
    push_group(
        &[AARCH64_PACKED_CLMUL_XOR_U64X2_REG],
        &[UseVector128, UseVector128, UseVector128, EarlyDefVector128],
        &[],
        &[],
        CLMUL_SCRATCH,
    );

    // Hosted syscall rows.
    for (key, syscall_register) in [
        (AARCH64_HOSTED_WRITE_BYTE_I32, "x8"),
        (AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32, "x16"),
    ] {
        push_group(
            &[key],
            &[UseGpr64],
            &["sp", "pc"],
            &[],
            &["x0", "x1", "x2", syscall_register, "nzcv"],
        );
    }
    for (key, syscall_register) in [
        (AARCH64_HOSTED_EXIT_PROCESS_I32, "x8"),
        (AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32, "x16"),
    ] {
        push_group(
            &[key],
            &[UseGpr64],
            &["pc"],
            &[],
            &["x0", syscall_register, "nzcv"],
        );
    }

    // Atomic fixed-operand rows.
    for (key, names, clobbers) in [
        (
            AARCH64_ATOMIC_UPDATE,
            ["x9", "x10", "x11"].as_slice(),
            ["x16", "x17"].as_slice(),
        ),
        (
            AARCH64_ATOMIC_COMPARE_EXCHANGE,
            ["x9", "x10", "x11", "x12"].as_slice(),
            ["x16", "x17", "nzcv"].as_slice(),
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
            clobbers: units(clobbers),
        });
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
        constraints.push(nzcv_clobbering_row(
            key,
            use_then_early_clobber(operands, input_count),
        ));
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: AARCH64_VECTOR_COPY_BYTES,
        operands: use_then_early_clobber(5, 3),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: units(&["nzcv", "q0", "q1", "q2", "q3"]),
    });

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
    for (arity, key) in aarch64_darwin_register_call_keys().into_iter().enumerate() {
        constraints.push(register_call_row(key, darwin, &ARG_REGS[..arity], &["x0"]));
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
    mixed_calls::append_constraints(&mut constraints, model);
    mixed_calls::append_normalized_foreign_constraints(&mut constraints, model);
    super::system_calls::append_constraints(&mut constraints, model);
    float_scalar_calls::append_constraints(&mut constraints, model);
    indirect_results::append_constraints(&mut constraints, model);
    super::vector_calls::append_constraints(&mut constraints, model);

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
