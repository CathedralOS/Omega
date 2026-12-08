use crate::register_model::physical_model::{GPR64, VECTOR128, VECTOR256};
use crate::register_model::{X86_64_ACCESSOR_READ, X86_64_ACCESSOR_WRITE};
use crate::register_model::{
    X86_64_ADD_I64, X86_64_ADD_I64_IMMEDIATE, X86_64_ADDRESS_OFFSET, X86_64_ATOMIC_BITWISE_UPDATE,
    X86_64_ATOMIC_COMPARE_EXCHANGE, X86_64_ATOMIC_LOAD, X86_64_ATOMIC_STORE, X86_64_ATOMIC_UPDATE,
    X86_64_BITS_TO_FLOAT32, X86_64_BITS_TO_FLOAT64, X86_64_BYTE_LITERAL_IMAGE_ADDRESS,
    X86_64_COMPARE_BYTE_SEQUENCES, X86_64_COMPARE_I64, X86_64_COMPARE_I64_IMMEDIATE,
    X86_64_COMPARE_I64_ZERO, X86_64_CONDITIONAL_BRANCH, X86_64_COPY_BYTES, X86_64_COPY_I64,
    X86_64_DIVIDE_I64, X86_64_DIVIDE_U64, X86_64_FLOAT32_TO_BITS, X86_64_FLOAT64_TO_BITS,
    X86_64_FRAME_ADDRESS, X86_64_HOSTED_EXIT_PROCESS_I32, X86_64_HOSTED_READ_BYTE,
    X86_64_HOSTED_WRITE_BYTE_I32, X86_64_INLINE_ASSEMBLY_DEFAULT, X86_64_JUMP,
    X86_64_LINUX_SYSTEM_CALL, X86_64_LOAD_ENCODED_SCALAR, X86_64_LOAD8, X86_64_LOAD8_INDEXED,
    X86_64_LOAD16, X86_64_LOAD32, X86_64_LOAD64, X86_64_MATERIALIZE_BOOLEAN,
    X86_64_MATERIALIZE_I64, X86_64_MICROSOFT_CALL, X86_64_MICROSOFT_RETURN,
    X86_64_MICROSOFT_RETURN_UNIT, X86_64_MULTIPLY_I64, X86_64_PACKED_ABS_DIFF_I16X8,
    X86_64_PACKED_ABS_DIFF_I16X8_REG, X86_64_PACKED_ABS_I8X16, X86_64_PACKED_ABS_I8X16_REG,
    X86_64_PACKED_ABS_I16X8, X86_64_PACKED_ABS_I16X8_REG, X86_64_PACKED_ABS_I32X4,
    X86_64_PACKED_ABS_I32X4_REG, X86_64_PACKED_ADD_F32X4, X86_64_PACKED_ADD_F32X4_REG,
    X86_64_PACKED_ADD_F32X8_REG, X86_64_PACKED_ADD_F64X2, X86_64_PACKED_ADD_F64X2_REG,
    X86_64_PACKED_ADD_I16X8, X86_64_PACKED_ADD_I16X8_REG, X86_64_PACKED_ADD_U8X16,
    X86_64_PACKED_ADD_U8X16_REG, X86_64_PACKED_ADD_U32X4, X86_64_PACKED_ADD_U32X4_REG,
    X86_64_PACKED_ADD_U64X2, X86_64_PACKED_ADD_U64X2_REG, X86_64_PACKED_AVG_U8X16,
    X86_64_PACKED_AVG_U8X16_REG, X86_64_PACKED_AVG_U16X8, X86_64_PACKED_AVG_U16X8_REG,
    X86_64_PACKED_BIT_AND_I16X8, X86_64_PACKED_BIT_AND_I16X8_REG, X86_64_PACKED_BIT_AND_U8X16,
    X86_64_PACKED_BIT_AND_U8X16_REG, X86_64_PACKED_BIT_AND_U32X4, X86_64_PACKED_BIT_AND_U32X4_REG,
    X86_64_PACKED_BIT_ANDNOT_I16X8, X86_64_PACKED_BIT_ANDNOT_I16X8_REG,
    X86_64_PACKED_BIT_ANDNOT_U32X4, X86_64_PACKED_BIT_ANDNOT_U32X4_REG, X86_64_PACKED_BIT_OR_U8X16,
    X86_64_PACKED_BIT_OR_U8X16_REG, X86_64_PACKED_BIT_OR_U32X4, X86_64_PACKED_BIT_OR_U32X4_REG,
    X86_64_PACKED_BIT_SELECT_I16X8_REG, X86_64_PACKED_BIT_XOR_U32X4,
    X86_64_PACKED_BIT_XOR_U32X4_REG, X86_64_PACKED_BIT_XOR_U64X2, X86_64_PACKED_BIT_XOR_U64X2_REG,
    X86_64_PACKED_CLMUL_STEP_U64X2, X86_64_PACKED_CLMUL_STEP_U64X2_REG,
    X86_64_PACKED_CLMUL_XOR_U64X2_REG, X86_64_PACKED_CMPEQ_F32X4, X86_64_PACKED_CMPEQ_F32X4_REG,
    X86_64_PACKED_CMPEQ_F64X2, X86_64_PACKED_CMPEQ_F64X2_REG, X86_64_PACKED_CMPEQ_I16X8,
    X86_64_PACKED_CMPEQ_I16X8_REG, X86_64_PACKED_CMPEQ_U8X16, X86_64_PACKED_CMPEQ_U8X16_REG,
    X86_64_PACKED_CMPEQ_U32X4, X86_64_PACKED_CMPEQ_U32X4_REG, X86_64_PACKED_CMPEQ_U64X2,
    X86_64_PACKED_CMPEQ_U64X2_REG, X86_64_PACKED_CMPGT_I8X16, X86_64_PACKED_CMPGT_I8X16_REG,
    X86_64_PACKED_CMPGT_I16X8, X86_64_PACKED_CMPGT_I16X8_REG, X86_64_PACKED_CMPGT_I32X4,
    X86_64_PACKED_CMPGT_I32X4_REG, X86_64_PACKED_CMPGT_I64X2, X86_64_PACKED_CMPGT_I64X2_REG,
    X86_64_PACKED_CMPLE_F32X4, X86_64_PACKED_CMPLE_F32X4_REG, X86_64_PACKED_CMPLE_F64X2,
    X86_64_PACKED_CMPLE_F64X2_REG, X86_64_PACKED_CMPLT_F32X4, X86_64_PACKED_CMPLT_F32X4_REG,
    X86_64_PACKED_CMPLT_F64X2, X86_64_PACKED_CMPLT_F64X2_REG, X86_64_PACKED_CONCAT_U8X8,
    X86_64_PACKED_CONCAT_U8X8_REG, X86_64_PACKED_COPY_128_REG, X86_64_PACKED_COPY_256_REG,
    X86_64_PACKED_DEINTERLEAVE3_U8X16, X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
    X86_64_PACKED_DEINTERLEAVE4_U8X16, X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
    X86_64_PACKED_DIV_F32X4, X86_64_PACKED_DIV_F32X4_REG, X86_64_PACKED_DIV_F64X2,
    X86_64_PACKED_DIV_F64X2_REG, X86_64_PACKED_FMA_F32X4, X86_64_PACKED_FMA_F32X4_REG,
    X86_64_PACKED_FMA_F32X8_REG, X86_64_PACKED_FMA_F64X2, X86_64_PACKED_FMA_F64X2_REG,
    X86_64_PACKED_FROM_GPR64_PAIR, X86_64_PACKED_FROM_GPR64_ZERO_EXTEND,
    X86_64_PACKED_HIGH_TO_GPR64, X86_64_PACKED_HSUM_F32X8_TO_F32_REG,
    X86_64_PACKED_INTERLEAVE3_U8X16, X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
    X86_64_PACKED_INTERLEAVE4_U8X8, X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    X86_64_PACKED_INTERLEAVE4_U8X16, X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
    X86_64_PACKED_LOAD_32_ZERO_EXTEND, X86_64_PACKED_LOAD_64_ZERO_EXTEND, X86_64_PACKED_LOAD_128,
    X86_64_PACKED_LOAD_256, X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND, X86_64_PACKED_MATERIALIZE_ZERO,
    X86_64_PACKED_MAX_I8X16, X86_64_PACKED_MAX_I8X16_REG, X86_64_PACKED_MAX_I16X8,
    X86_64_PACKED_MAX_I16X8_REG, X86_64_PACKED_MAX_I32X4, X86_64_PACKED_MAX_I32X4_REG,
    X86_64_PACKED_MAX_U8X16, X86_64_PACKED_MAX_U8X16_REG, X86_64_PACKED_MAX_U16X8,
    X86_64_PACKED_MAX_U16X8_REG, X86_64_PACKED_MAX_U32X4, X86_64_PACKED_MAX_U32X4_REG,
    X86_64_PACKED_MIN_I8X16, X86_64_PACKED_MIN_I8X16_REG, X86_64_PACKED_MIN_I16X8,
    X86_64_PACKED_MIN_I16X8_REG, X86_64_PACKED_MIN_I32X4, X86_64_PACKED_MIN_I32X4_REG,
    X86_64_PACKED_MIN_U8X16, X86_64_PACKED_MIN_U8X16_REG, X86_64_PACKED_MIN_U16X8,
    X86_64_PACKED_MIN_U16X8_REG, X86_64_PACKED_MIN_U32X4, X86_64_PACKED_MIN_U32X4_REG,
    X86_64_PACKED_MOVEMASK_U8X16, X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4,
    X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG, X86_64_PACKED_MUL_F32X4, X86_64_PACKED_MUL_F32X4_REG,
    X86_64_PACKED_MUL_F32X8_REG, X86_64_PACKED_MUL_F64X2, X86_64_PACKED_MUL_F64X2_REG,
    X86_64_PACKED_MUL_HIGH_I16X8, X86_64_PACKED_MUL_HIGH_I16X8_REG,
    X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8, X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    X86_64_PACKED_MUL_HIGH_U16X8, X86_64_PACKED_MUL_HIGH_U16X8_REG, X86_64_PACKED_MUL_I16X8,
    X86_64_PACKED_MUL_I16X8_REG, X86_64_PACKED_MUL_I32X4, X86_64_PACKED_MUL_I32X4_REG,
    X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING, X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4, X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_SATURATING_ADD_I8X16, X86_64_PACKED_SATURATING_ADD_I8X16_REG,
    X86_64_PACKED_SATURATING_ADD_I16X8, X86_64_PACKED_SATURATING_ADD_I16X8_REG,
    X86_64_PACKED_SATURATING_ADD_U8X16, X86_64_PACKED_SATURATING_ADD_U8X16_REG,
    X86_64_PACKED_SATURATING_ADD_U16X8, X86_64_PACKED_SATURATING_ADD_U16X8_REG,
    X86_64_PACKED_SATURATING_SUB_I8X16, X86_64_PACKED_SATURATING_SUB_I8X16_REG,
    X86_64_PACKED_SATURATING_SUB_I16X8, X86_64_PACKED_SATURATING_SUB_I16X8_REG,
    X86_64_PACKED_SATURATING_SUB_U8X16, X86_64_PACKED_SATURATING_SUB_U8X16_REG,
    X86_64_PACKED_SATURATING_SUB_U16X8, X86_64_PACKED_SATURATING_SUB_U16X8_REG,
    X86_64_PACKED_SHIFT_LEFT_I16X8, X86_64_PACKED_SHIFT_LEFT_I16X8_REG,
    X86_64_PACKED_SHIFT_LEFT_U32X4, X86_64_PACKED_SHIFT_LEFT_U32X4_REG,
    X86_64_PACKED_SHIFT_LEFT_U64X2, X86_64_PACKED_SHIFT_LEFT_U64X2_REG,
    X86_64_PACKED_SHIFT_RIGHT_I16X8, X86_64_PACKED_SHIFT_RIGHT_I16X8_REG,
    X86_64_PACKED_SHIFT_RIGHT_I32X4, X86_64_PACKED_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2, X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
    X86_64_PACKED_SHUFFLE_GENERAL_I16X8, X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
    X86_64_PACKED_SHUFFLE_I16X8, X86_64_PACKED_SHUFFLE_I16X8_REG, X86_64_PACKED_SPLAT_F32X8_REG,
    X86_64_PACKED_SQRT_F32X4, X86_64_PACKED_SQRT_F32X4_REG, X86_64_PACKED_SQRT_F64X2,
    X86_64_PACKED_SQRT_F64X2_REG, X86_64_PACKED_STORE_32, X86_64_PACKED_STORE_64,
    X86_64_PACKED_STORE_128, X86_64_PACKED_STORE_256, X86_64_PACKED_SUB_F32X4,
    X86_64_PACKED_SUB_F32X4_REG, X86_64_PACKED_SUB_F32X8_REG, X86_64_PACKED_SUB_F64X2,
    X86_64_PACKED_SUB_F64X2_REG, X86_64_PACKED_SUB_I16X8, X86_64_PACKED_SUB_I16X8_REG,
    X86_64_PACKED_SUB_I32X4, X86_64_PACKED_SUB_I32X4_REG, X86_64_PACKED_SUB_U8X16,
    X86_64_PACKED_SUB_U8X16_REG, X86_64_PACKED_SUB_U64X2, X86_64_PACKED_SUB_U64X2_REG,
    X86_64_PACKED_TBL_U8X16, X86_64_PACKED_TBL_U8X16_REG, X86_64_PACKED_TO_GPR64,
    X86_64_PACKED_UDOT_U8X16_TO_U32X4, X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
    X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8, X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
    X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4, X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_I16X4_TO_I32X4, X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4, X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_U8X4_TO_I16X8, X86_64_PACKED_WIDEN_U8X8_TO_I16X8,
    X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG, X86_64_REMAINDER_I64, X86_64_REMAINDER_U64,
    X86_64_SATURATING_ADD_CLAMPED, X86_64_SATURATING_ADD_U64, X86_64_SATURATING_DIVIDE_SIGNED,
    X86_64_SATURATING_MULTIPLY_CLAMPED, X86_64_SATURATING_MULTIPLY_U64,
    X86_64_SATURATING_SUBTRACT_CLAMPED, X86_64_SATURATING_SUBTRACT_UNSIGNED,
    X86_64_SCALED_INDEXED_LOAD, X86_64_SCAN_BYTE_SEQUENCE, X86_64_SHIFT_I64, X86_64_STORE,
    X86_64_STORE_ENCODED_SCALAR, X86_64_STORE64, X86_64_SUBTRACT_I64,
    X86_64_SUBTRACT_I64_IMMEDIATE, X86_64_SYSTEM_V_CALL, X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64,
    X86_64_SYSTEM_V_RETURN, X86_64_SYSTEM_V_RETURN_UNIT, X86_64_TRAPPING_BINARY,
    X86_64_TRAPPING_CONVERT, X86_64_TRAPPING_FIXED_PAIR, X86_64_TRAPPING_SHIFT, X86_64_VZEROUPPER,
    X86_64_ZERO_BYTES, canonical_x86_64_physical_register_model_identity,
    validated_x86_64_physical_register_model, x86_64_microsoft_aggregate_call_keys,
    x86_64_microsoft_aggregate_return_keys, x86_64_microsoft_register_call_keys,
    x86_64_microsoft_register_unit_call_keys, x86_64_required_register_constraints,
    x86_64_system_v_aggregate_call_keys, x86_64_system_v_aggregate_return_keys,
    x86_64_system_v_register_call_keys, x86_64_system_v_register_unit_call_keys,
};
use crate::register_model::{
    float_scalar_calls, indirect_results, mixed_aggregate_calls, mixed_calls, packed_memory,
};
use register_model::complement;
use register_model::{
    PreparedRegisterConstraintCatalog, PreservationConvention, RegisterClassId,
    RegisterConstraintCatalog, RegisterConstraintCatalogValidationError, RegisterConstraintId,
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess as Access,
    RegisterOperandConstraint, RegisterUnitId, ValidatedPhysicalRegisterModel, sorted_units,
    validate_register_constraint_catalog,
};
use target::Architecture;

pub fn x86_64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> RegisterConstraintCatalog {
    let physical = model.model();
    assert_eq!(physical.architecture, Architecture::X86_64);

    let view = |name: &str| {
        physical
            .view_named(name)
            .unwrap_or_else(|| panic!("validated x86-64 model must define {name}"))
    };
    let merged_units = |base: Vec<RegisterUnitId>, names: &[&str]| {
        sorted_units(
            base.into_iter().chain(
                names
                    .iter()
                    .flat_map(|name| view(name).units.iter().copied()),
            ),
        )
    };
    let fixed = |operand: u16, access: Access, name: &str| {
        RegisterOperandConstraint::fixed(operand, access, view(name))
    };
    let allocatable = |operand: u16, access: Access, class: RegisterClassId| {
        RegisterOperandConstraint::allocatable(operand, access, class)
    };
    let convention = |name: &str| {
        physical
            .convention_named(name)
            .unwrap_or_else(|| panic!("validated x86-64 model must define {name}"))
    };

    let rsp_units = view("rsp").units.clone();
    let rip_units = view("rip").units.clone();
    let rax_units = view("rax").units.clone();
    let control_defs = sorted_units(rsp_units.iter().copied().chain(rip_units.iter().copied()));
    let call_clobbers = |convention: &PreservationConvention| {
        convention
            .caller_saved
            .iter()
            .copied()
            .filter(|unit| !rax_units.contains(unit) && !control_defs.contains(unit))
            .collect::<Vec<_>>()
    };

    let sysv = convention("system-v-amd64");
    let microsoft = convention("microsoft-x64");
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
    let condition_clobbering_row = |id, key, operands| RegisterInstructionConstraint {
        clobbers: view("condition_flags").units.clone(),
        ..instruction_row(id, key, operands)
    };
    let condition_defining_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_defs: view("condition_flags").units.clone(),
        ..instruction_row(id, key, operands)
    };
    let return_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: rsp_units.clone(),
        implicit_defs: control_defs.clone(),
        ..instruction_row(id, key, operands)
    };
    let jump_row = |id, key, operands| RegisterInstructionConstraint {
        implicit_uses: rip_units.clone(),
        implicit_defs: rip_units.clone(),
        ..instruction_row(id, key, operands)
    };
    let all_units = physical
        .units
        .iter()
        .map(|unit| unit.id)
        .collect::<Vec<_>>();
    let fixed_machine_state =
        sorted_units(rsp_units.iter().copied().chain(rip_units.iter().copied()));
    let syscall_clobbers = sorted_units(
        view("rcx")
            .units
            .iter()
            .copied()
            .chain(view("r11").units.iter().copied())
            .chain(view("rflags").units.iter().copied()),
    );

    let mut port_write = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_PORT_WRITE,
        Vec::new(),
    );
    port_write.clobbers = sorted_units(
        ["rax", "rdx", "r10", "r11"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let register_access_rows = [
        (crate::X86_64_PORT_REGISTER_READ, true, false),
        (crate::X86_64_PORT_REGISTER_WRITE, false, false),
        (crate::X86_64_MODEL_SPECIFIC_READ, true, true),
        (crate::X86_64_MODEL_SPECIFIC_WRITE, false, true),
    ]
    .map(|(key, read, model_specific)| {
        let mut row = instruction_row(
            RegisterConstraintId(0),
            key,
            vec![
                allocatable(0, Access::Use, view("rax").class),
                allocatable(
                    1,
                    if read { Access::Def } else { Access::Use },
                    view("rax").class,
                ),
            ],
        );
        let mut scratch = vec!["rax", "rdx", "r10"];
        if !read || model_specific {
            scratch.push("r11");
        }
        if model_specific {
            scratch.push("rcx");
        }
        row.clobbers = sorted_units(
            scratch
                .into_iter()
                .flat_map(|name| view(name).units.iter().copied()),
        );
        row
    });
    let mut flags_snapshot = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_FLAGS_SNAPSHOT,
        vec![allocatable(0, Access::Def, GPR64)],
    );
    flags_snapshot.implicit_uses = sorted_units(
        ["rflags", "rsp"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    flags_snapshot.clobbers = sorted_units(
        ["r10", "r15"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut time_stamp_counter_read = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_TIME_STAMP_COUNTER_READ,
        vec![allocatable(0, Access::Def, GPR64)],
    );
    time_stamp_counter_read.clobbers = sorted_units(
        ["rax", "rdx"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut flags_restore = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_FLAGS_RESTORE,
        vec![allocatable(0, Access::Use, GPR64)],
    );
    flags_restore.implicit_uses = sorted_units(view("rsp").units.iter().copied());
    flags_restore.implicit_defs = sorted_units(view("rflags").units.iter().copied());
    flags_restore.clobbers = flags_snapshot.clobbers.clone();
    let mut global_descriptor_table = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_GLOBAL_DESCRIPTOR_TABLE,
        vec![allocatable(0, Access::Use, GPR64)],
    );
    global_descriptor_table.clobbers = sorted_units(view("r10").units.iter().copied());
    let mut fx_state_save = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_FX_STATE_SAVE,
        vec![allocatable(0, Access::Use, GPR64)],
    );
    fx_state_save.implicit_uses = sorted_units(view("mxcsr").units.iter().copied());
    fx_state_save.clobbers = sorted_units(view("r10").units.iter().copied());
    let mut fx_state_restore = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_FX_STATE_RESTORE,
        vec![allocatable(0, Access::Use, GPR64)],
    );
    fx_state_restore.implicit_defs = sorted_units(view("mxcsr").units.iter().copied());
    fx_state_restore.clobbers = sorted_units(
        [
            "r10", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
            "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ]
        .into_iter()
        .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut privilege_interrupt_return = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_PRIVILEGE_INTERRUPT_RETURN,
        (0..5)
            .map(|position| allocatable(position, Access::Use, GPR64))
            .collect(),
    );
    privilege_interrupt_return.implicit_uses = sorted_units(view("rsp").units.iter().copied());
    privilege_interrupt_return.implicit_defs = sorted_units(
        ["rflags", "rsp"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut privilege_interrupt_return_full_context = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_PRIVILEGE_INTERRUPT_RETURN_FULL_CONTEXT,
        (0..6)
            .map(|position| allocatable(position, Access::Use, GPR64))
            .collect(),
    );
    privilege_interrupt_return_full_context.implicit_uses =
        sorted_units(view("rsp").units.iter().copied());
    privilege_interrupt_return_full_context.implicit_defs = sorted_units(
        ["rflags", "rsp"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    privilege_interrupt_return_full_context.clobbers = sorted_units(
        [
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12",
            "r13", "r14", "r15",
        ]
        .into_iter()
        .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut privilege_system_return = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_PRIVILEGE_SYSTEM_RETURN,
        (0..2)
            .map(|position| allocatable(position, Access::Use, GPR64))
            .collect(),
    );
    privilege_system_return.implicit_defs = sorted_units(view("rflags").units.iter().copied());
    privilege_system_return.clobbers = sorted_units(
        ["rcx", "r10", "r11"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut privilege_system_return_full_context = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_PRIVILEGE_SYSTEM_RETURN_FULL_CONTEXT,
        (0..4)
            .map(|position| allocatable(position, Access::Use, GPR64))
            .collect(),
    );
    privilege_system_return_full_context.implicit_uses =
        sorted_units(view("rsp").units.iter().copied());
    privilege_system_return_full_context.implicit_defs = sorted_units(
        ["rflags", "rsp"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    privilege_system_return_full_context.clobbers = sorted_units(
        [
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12",
            "r13", "r14", "r15",
        ]
        .into_iter()
        .flat_map(|name| view(name).units.iter().copied()),
    );
    let mut task_register_activate = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_TASK_REGISTER_ACTIVATE,
        vec![
            fixed(0, Access::Use, "rdi"),
            fixed(1, Access::Use, "rsi"),
            fixed(2, Access::Use, "rdx"),
            fixed(3, Access::Use, "rcx"),
            fixed(4, Access::Use, "r8"),
            fixed(5, Access::Def, "rax"),
        ],
    );
    task_register_activate.implicit_uses = sorted_units(
        ["rsp", "control_flags"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    task_register_activate.clobbers = sorted_units(
        ["r9", "r10", "r11", "condition_flags"]
            .into_iter()
            .flat_map(|name| view(name).units.iter().copied()),
    );
    let installed_row = |key, operands, scratch: &[&str], flags_stack: bool| {
        let mut row = instruction_row(RegisterConstraintId(0), key, operands);
        if flags_stack {
            row.implicit_uses = sorted_units(
                ["rsp", "control_flags"]
                    .into_iter()
                    .flat_map(|name| view(name).units.iter().copied()),
            );
        }
        row.clobbers = sorted_units(
            scratch
                .iter()
                .flat_map(|name| view(name).units.iter().copied()),
        );
        row
    };
    let installed_interrupt_cpu_check = installed_row(
        crate::X86_64_INSTALLED_INTERRUPT_CPU_CHECK,
        vec![
            fixed(0, Access::Use, "rdi"),
            fixed(1, Access::Use, "rsi"),
            fixed(2, Access::Use, "rcx"),
            fixed(3, Access::Def, "rax"),
        ],
        &["r9", "r10", "r11", "condition_flags"],
        true,
    );
    let installed_interrupt_task_commit = installed_row(
        crate::X86_64_INSTALLED_INTERRUPT_TASK_COMMIT,
        vec![
            fixed(0, Access::Use, "rdi"),
            fixed(1, Access::Use, "rsi"),
            fixed(2, Access::Use, "rcx"),
        ],
        &[
            "rax",
            "rdx",
            "r8",
            "r9",
            "r10",
            "r11",
            "condition_flags",
            "control_flags",
        ],
        true,
    );
    let installed_interrupt_table_publication = installed_row(
        crate::X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION,
        vec![fixed(0, Access::Use, "rdi"), fixed(1, Access::Use, "rcx")],
        &["rax"],
        false,
    );
    let task_register_read = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_TASK_REGISTER_READ,
        vec![allocatable(0, Access::Def, GPR64)],
    );
    let segment_reload = |key, scratch: &[&str]| {
        let mut row = instruction_row(
            RegisterConstraintId(0),
            key,
            vec![
                fixed(0, Access::Use, "rdi"),
                fixed(1, Access::Use, "rdx"),
                fixed(2, Access::Use, "rcx"),
                fixed(3, Access::Use, "r8"),
                fixed(4, Access::Def, "rax"),
            ],
        );
        row.implicit_uses = sorted_units(
            ["rsp", "control_flags"]
                .into_iter()
                .flat_map(|name| view(name).units.iter().copied()),
        );
        row.clobbers = sorted_units(
            scratch
                .iter()
                .flat_map(|name| view(name).units.iter().copied()),
        );
        row
    };
    let code_segment_reload = segment_reload(
        crate::X86_64_CODE_SEGMENT_RELOAD,
        &["r9", "r10", "condition_flags"],
    );
    let data_segment_reload = segment_reload(
        crate::X86_64_DATA_SEGMENT_RELOAD,
        &["rcx", "rdx", "r8", "r9", "r10", "r11", "condition_flags"],
    );
    let segment_selector_read = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_SEGMENT_SELECTOR_READ,
        vec![allocatable(0, Access::Def, GPR64)],
    );
    let control_rows = [
        (crate::X86_64_CONTROL_REGISTER_READ, true),
        (crate::X86_64_CONTROL_REGISTER_WRITE, false),
    ]
    .map(|(key, read)| {
        let mut row = instruction_row(
            RegisterConstraintId(0),
            key,
            vec![allocatable(
                0,
                if read { Access::Def } else { Access::Use },
                GPR64,
            )],
        );
        let scratch = if read {
            &["r10", "r15"][..]
        } else {
            &["rax", "r10", "r11", "r15"][..]
        };
        row.clobbers = sorted_units(
            scratch
                .iter()
                .flat_map(|name| view(name).units.iter().copied()),
        );
        row
    });
    let mut interrupt_control = instruction_row(
        RegisterConstraintId(0),
        crate::X86_64_INTERRUPT_CONTROL,
        Vec::new(),
    );
    interrupt_control.implicit_uses = sorted_units(view("control_flags").units.iter().copied());
    interrupt_control.implicit_defs = interrupt_control.implicit_uses.clone();
    let mut constraints = vec![
        interrupt_control,
        instruction_row(
            RegisterConstraintId(0),
            crate::X86_64_MEMORY_FENCE,
            Vec::new(),
        ),
        flags_snapshot,
        flags_restore,
        global_descriptor_table,
        fx_state_save,
        fx_state_restore,
        privilege_interrupt_return,
        privilege_interrupt_return_full_context,
        privilege_system_return,
        privilege_system_return_full_context,
        task_register_activate,
        task_register_read,
        installed_interrupt_cpu_check,
        installed_interrupt_task_commit,
        installed_interrupt_table_publication,
        code_segment_reload,
        data_segment_reload,
        segment_selector_read,
        control_rows[0].clone(),
        control_rows[1].clone(),
        port_write,
        instruction_row(
            RegisterConstraintId(0),
            crate::X86_64_PROCESSOR_HALT,
            Vec::new(),
        ),
        instruction_row(
            RegisterConstraintId(0),
            crate::X86_64_SWAP_GS_BASE,
            Vec::new(),
        ),
        time_stamp_counter_read,
        instruction_row(
            RegisterConstraintId(0),
            crate::X86_64_SOFTWARE_INTERRUPT,
            Vec::new(),
        ),
        instruction_row(
            RegisterConstraintId(0),
            crate::X86_64_ATOMIC_FENCE,
            Vec::new(),
        ),
        jump_row(RegisterConstraintId(0), crate::X86_64_CRASH, Vec::new()),
        RegisterInstructionConstraint {
            clobbers: crate::register_model::units_of(&["control_flags"]),
            ..jump_row(
                RegisterConstraintId(0),
                crate::X86_64_PRIVILEGED_CRASH,
                Vec::new(),
            )
        },
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key: X86_64_SYSTEM_V_CALL,
            operands: ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
                .into_iter()
                .enumerate()
                .map(|(operand, name)| {
                    fixed(
                        u16::try_from(operand).expect("operand index fits u16"),
                        Access::Use,
                        name,
                    )
                })
                .chain([fixed(6, Access::Def, "rax")])
                .collect(),
            implicit_uses: rsp_units.clone(),
            implicit_defs: control_defs.clone(),
            clobbers: call_clobbers(sysv),
        },
        RegisterInstructionConstraint {
            id: RegisterConstraintId(1),
            key: X86_64_MICROSOFT_CALL,
            operands: ["rcx", "rdx", "r8", "r9"]
                .into_iter()
                .enumerate()
                .map(|(operand, name)| {
                    fixed(
                        u16::try_from(operand).expect("operand index fits u16"),
                        Access::Use,
                        name,
                    )
                })
                .chain([fixed(4, Access::Def, "rax")])
                .collect(),
            implicit_uses: rsp_units.clone(),
            implicit_defs: control_defs.clone(),
            clobbers: call_clobbers(microsoft),
        },
        RegisterInstructionConstraint {
            id: RegisterConstraintId(18),
            key: X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64,
            operands: vec![
                fixed(0, Access::Use, "rdi"),
                fixed(1, Access::Use, "rsi"),
                fixed(2, Access::Def, "rax"),
            ],
            implicit_uses: sorted_units(rsp_units.iter().copied().chain(rip_units.iter().copied())),
            implicit_defs: control_defs.clone(),
            clobbers: call_clobbers(sysv),
        },
        return_row(
            RegisterConstraintId(2),
            X86_64_SYSTEM_V_RETURN,
            vec![fixed(0, Access::Use, "rax")],
        ),
        return_row(
            RegisterConstraintId(3),
            X86_64_MICROSOFT_RETURN,
            vec![fixed(0, Access::Use, "rax")],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(4),
            key: X86_64_LINUX_SYSTEM_CALL,
            operands: ["rax", "rdi", "rsi", "rdx", "r10", "r8", "r9"]
                .into_iter()
                .enumerate()
                .map(|(operand, name)| {
                    fixed(
                        u16::try_from(operand).expect("operand index fits u16"),
                        if operand == 0 {
                            Access::UseDef
                        } else {
                            Access::Use
                        },
                        name,
                    )
                })
                .collect(),
            implicit_uses: rip_units.clone(),
            implicit_defs: rip_units.clone(),
            clobbers: syscall_clobbers,
        },
        RegisterInstructionConstraint {
            id: RegisterConstraintId(5),
            key: X86_64_INLINE_ASSEMBLY_DEFAULT,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: complement(&all_units, &fixed_machine_state, &[]),
        },
        instruction_row(
            RegisterConstraintId(6),
            X86_64_MATERIALIZE_I64,
            vec![allocatable(0, Access::Def, GPR64)],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(6),
            key: X86_64_MATERIALIZE_BOOLEAN,
            operands: vec![allocatable(0, Access::Def, GPR64)],
            implicit_uses: view("condition_flags").units.clone(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        },
        instruction_row(
            RegisterConstraintId(7),
            X86_64_COPY_I64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, GPR64),
            ],
        ),
        condition_clobbering_row(
            RegisterConstraintId(0),
            crate::X86_64_EXTEND_INTEGER_WORD,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, GPR64),
            ],
        ),
        condition_defining_row(
            RegisterConstraintId(8),
            X86_64_COMPARE_I64_ZERO,
            vec![allocatable(0, Access::Use, GPR64)],
        ),
        RegisterInstructionConstraint {
            id: RegisterConstraintId(9),
            key: X86_64_CONDITIONAL_BRANCH,
            operands: Vec::new(),
            implicit_uses: sorted_units(
                view("condition_flags")
                    .units
                    .iter()
                    .copied()
                    .chain(view("rip").units.iter().copied()),
            ),
            implicit_defs: view("rip").units.clone(),
            clobbers: Vec::new(),
        },
        instruction_row(
            RegisterConstraintId(10),
            X86_64_ADD_I64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                allocatable(2, Access::Def, GPR64),
            ],
        ),
        instruction_row(
            RegisterConstraintId(11),
            X86_64_ADD_I64_IMMEDIATE,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, GPR64),
            ],
        ),
        condition_clobbering_row(
            RegisterConstraintId(12),
            X86_64_SUBTRACT_I64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                allocatable(2, Access::Def, GPR64),
            ],
        ),
        instruction_row(
            RegisterConstraintId(13),
            X86_64_SUBTRACT_I64_IMMEDIATE,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, GPR64),
            ],
        ),
        condition_clobbering_row(
            RegisterConstraintId(20),
            X86_64_MULTIPLY_I64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                allocatable(2, Access::Def, GPR64),
            ],
        ),
        condition_defining_row(
            RegisterConstraintId(17),
            X86_64_COMPARE_I64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
            ],
        ),
        condition_defining_row(
            RegisterConstraintId(19),
            X86_64_COMPARE_I64_IMMEDIATE,
            vec![allocatable(0, Access::Use, GPR64)],
        ),
        return_row(
            RegisterConstraintId(14),
            X86_64_SYSTEM_V_RETURN_UNIT,
            Vec::new(),
        ),
        return_row(
            RegisterConstraintId(15),
            X86_64_MICROSOFT_RETURN_UNIT,
            Vec::new(),
        ),
        jump_row(RegisterConstraintId(0), X86_64_JUMP, Vec::new()),
    ];

    let saturation_output = super::early_clobber(allocatable(2, Access::Def, GPR64));
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_SATURATING_SUBTRACT_UNSIGNED,
        vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, GPR64),
            saturation_output,
        ],
    ));
    macro_rules! fixed_rax_pair {
        ($key:expr) => {
            constraints.push(condition_clobbering_row(
                RegisterConstraintId(0),
                $key,
                vec![
                    fixed(0, Access::Use, "rax"),
                    fixed(1, Access::Use, "rcx"),
                    fixed(2, Access::Def, "rax"),
                    fixed(3, Access::Def, "rdx"),
                ],
            ));
        };
    }
    fixed_rax_pair!(X86_64_REMAINDER_I64);
    fixed_rax_pair!(X86_64_DIVIDE_I64);
    fixed_rax_pair!(X86_64_REMAINDER_U64);
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_SHIFT_I64,
        vec![
            allocatable(0, Access::Use, GPR64),
            fixed(1, Access::Use, "rcx"),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
        ],
    ));
    for key in [X86_64_DIVIDE_U64, X86_64_SATURATING_DIVIDE_SIGNED] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                fixed(0, Access::Use, "rax"),
                allocatable(1, Access::Use, GPR64),
                fixed(2, Access::Def, "rax"),
                fixed(3, Access::Use, "rdx"),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: ["rdx", "condition_flags"]
                .into_iter()
                .flat_map(|name| view(name).units.iter().copied())
                .collect(),
        });
    }
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_SATURATING_ADD_U64,
        vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, GPR64),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
        ],
    ));
    for key in [
        X86_64_SATURATING_ADD_CLAMPED,
        X86_64_SATURATING_SUBTRACT_CLAMPED,
        X86_64_SATURATING_MULTIPLY_CLAMPED,
        X86_64_TRAPPING_BINARY,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                super::early_clobber(allocatable(2, Access::Def, GPR64)),
                super::early_clobber(allocatable(3, Access::Def, GPR64)),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: view("condition_flags").units.clone(),
        });
    }
    fixed_rax_pair!(X86_64_SATURATING_MULTIPLY_U64);
    fixed_rax_pair!(X86_64_TRAPPING_FIXED_PAIR);
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_TRAPPING_SHIFT,
        vec![
            allocatable(0, Access::Use, GPR64),
            fixed(1, Access::Use, "rcx"),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
            super::early_clobber(allocatable(3, Access::Def, GPR64)),
        ],
    ));
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_TRAPPING_CONVERT,
        vec![
            allocatable(0, Access::Use, GPR64),
            super::early_clobber(allocatable(1, Access::Def, GPR64)),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
        ],
    ));
    let scalar_call = constraints
        .iter()
        .find(|row| row.key == X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64)
        .expect("pair call row")
        .clone();
    constraints.extend(register_access_rows);
    for (arity, key) in x86_64_system_v_register_call_keys().into_iter().enumerate() {
        if key == X86_64_SYSTEM_V_CALL_I64_PAIR_TO_I64 {
            continue;
        }
        let mut call = scalar_call.clone();
        call.key = key;
        call.operands = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
            .into_iter()
            .take(arity)
            .enumerate()
            .map(|(index, name)| fixed(index as u16, Access::Use, name))
            .chain([fixed(arity as u16, Access::Def, "rax")])
            .collect();
        constraints.push(call);
    }

    for (ordinal, key) in x86_64_system_v_aggregate_call_keys()
        .into_iter()
        .enumerate()
    {
        let arity = ordinal % 7;
        let fragments = ordinal / 7 + 1;
        let mut call = scalar_call.clone();
        call.key = key;
        call.operands =
            ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
                .into_iter()
                .take(arity)
                .enumerate()
                .map(|(position, name)| fixed(position as u16, Access::Use, name))
                .chain(
                    ["rax", "rdx"].into_iter().take(fragments).enumerate().map(
                        |(position, name)| fixed((arity + position) as u16, Access::Def, name),
                    ),
                )
                .collect();
        for name in ["rax", "rdx"].into_iter().take(fragments) {
            call.clobbers
                .retain(|unit| !view(name).write_units.contains(unit));
        }
        constraints.push(call);
    }
    let returned = constraints
        .iter()
        .find(|row| row.key == X86_64_SYSTEM_V_RETURN)
        .expect("canonical return row")
        .clone();
    for (ordinal, key) in x86_64_system_v_aggregate_return_keys()
        .into_iter()
        .enumerate()
    {
        let mut row = returned.clone();
        row.key = key;
        row.operands = ["rax", "rdx"]
            .into_iter()
            .take(ordinal + 1)
            .enumerate()
            .map(|(position, name)| fixed(position as u16, Access::Use, name))
            .collect();
        constraints.push(row);
    }
    let abi_call = constraints
        .iter()
        .find(|row| row.key == X86_64_MICROSOFT_CALL)
        .expect("canonical ABI call row")
        .clone();
    for ((arity, key), aggregate_key) in x86_64_microsoft_register_call_keys()
        .into_iter()
        .enumerate()
        .zip(x86_64_microsoft_aggregate_call_keys())
    {
        let mut call = abi_call.clone();
        call.key = key;
        call.implicit_uses = sorted_units(
            view("rsp")
                .units
                .iter()
                .copied()
                .chain(view("rip").units.iter().copied()),
        );
        call.operands = ["rcx", "rdx", "r8", "r9"]
            .into_iter()
            .take(arity)
            .enumerate()
            .map(|(index, name)| fixed(index as u16, Access::Use, name))
            .chain([fixed(arity as u16, Access::Def, "rax")])
            .collect();
        constraints.push(call.clone());
        call.key = aggregate_key;
        call.clobbers
            .retain(|unit| !view("rax").write_units.contains(unit));
        constraints.push(call);
    }
    let mut returned = returned;
    returned.key = x86_64_microsoft_aggregate_return_keys()[0];
    constraints.push(returned);

    for (key, operands, uses) in [
        (
            X86_64_STORE,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
            ],
            Vec::new(),
        ),
        (
            X86_64_ADDRESS_OFFSET,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, GPR64),
            ],
            Vec::new(),
        ),
        (
            X86_64_LOAD8_INDEXED,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                allocatable(2, Access::Def, GPR64),
            ],
            Vec::new(),
        ),
        (
            X86_64_SCALED_INDEXED_LOAD,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                allocatable(2, Access::Def, GPR64),
            ],
            Vec::new(),
        ),
        (
            X86_64_LOAD64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, GPR64),
            ],
            Vec::new(),
        ),
        (
            X86_64_STORE64,
            vec![
                allocatable(0, Access::Use, GPR64),
                super::early_clobber(allocatable(1, Access::Def, GPR64)),
            ],
            view("rsp").units.clone(),
        ),
        (
            X86_64_FRAME_ADDRESS,
            vec![allocatable(0, Access::Def, GPR64)],
            view("rsp").units.clone(),
        ),
        (
            X86_64_BYTE_LITERAL_IMAGE_ADDRESS,
            vec![allocatable(0, Access::Def, GPR64)],
            Vec::new(),
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: uses,
            implicit_defs: Vec::new(),
            clobbers: if matches!(key, X86_64_STORE64 | X86_64_FRAME_ADDRESS) {
                view("condition_flags").units.clone()
            } else {
                Vec::new()
            },
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_HOSTED_WRITE_BYTE_I32,
        operands: vec![allocatable(0, Access::Use, GPR64)],
        implicit_uses: merged_units(view("rsp").units.clone(), &["rip"]),
        implicit_defs: Vec::new(),
        clobbers: merged_units(
            Vec::new(),
            &["rax", "rdi", "rsi", "rdx", "rcx", "r11", "rflags"],
        ),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_HOSTED_READ_BYTE,
        operands: Vec::new(),
        implicit_uses: merged_units(view("rsp").units.clone(), &["rip"]),
        implicit_defs: Vec::new(),
        clobbers: merged_units(
            Vec::new(),
            &["rax", "rdi", "rsi", "rdx", "rcx", "r11", "rflags"],
        ),
    });
    {
        let key = X86_64_HOSTED_EXIT_PROCESS_I32;
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![allocatable(0, Access::Use, GPR64)],
            implicit_uses: view("rip").units.clone(),
            implicit_defs: Vec::new(),
            clobbers: merged_units(Vec::new(), &["rax", "rdi", "rcx", "r11", "rflags"]),
        });
    }
    for (scalar_key, unit_key) in x86_64_system_v_register_call_keys()
        .into_iter()
        .zip(x86_64_system_v_register_unit_call_keys())
        .chain(
            x86_64_microsoft_register_call_keys()
                .into_iter()
                .zip(x86_64_microsoft_register_unit_call_keys()),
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
                .chain(view("rax").units.iter().copied()),
        );
        constraints.push(call);
    }
    for (key, source_class, destination_class) in [
        (X86_64_LOAD8, GPR64, GPR64),
        (X86_64_LOAD16, GPR64, GPR64),
        (X86_64_LOAD32, GPR64, GPR64),
        (X86_64_FLOAT32_TO_BITS, VECTOR128, GPR64),
        (X86_64_FLOAT64_TO_BITS, VECTOR128, GPR64),
        (X86_64_BITS_TO_FLOAT32, GPR64, VECTOR128),
        (X86_64_BITS_TO_FLOAT64, GPR64, VECTOR128),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, Access::Use, source_class),
                allocatable(1, Access::Def, destination_class),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        });
    }
    for (key, inputs) in [
        (crate::X86_64_IEEE_FLOAT_ARITHMETIC, 2),
        (crate::X86_64_IEEE_FLOAT_DIRECTED_BINARY, 2),
        (crate::X86_64_IEEE_FLOAT_DIRECTED_UNARY, 1),
        (crate::X86_64_IEEE_FLOAT_UNARY, 1),
        (crate::X86_64_IEEE_FLOAT_TERNARY, 3),
    ] {
        let mut operands = (0..inputs)
            .map(|index| allocatable(index, Access::Use, GPR64))
            .collect::<Vec<_>>();
        operands.push(allocatable(inputs, Access::Def, GPR64));
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: sorted_units(
                view("mxcsr").units.iter().copied().chain(
                    (key == crate::X86_64_IEEE_FLOAT_DIRECTED_BINARY
                        || key == crate::X86_64_IEEE_FLOAT_DIRECTED_UNARY)
                        .then(|| view("rsp").units.iter().copied())
                        .into_iter()
                        .flatten(),
                ),
            ),
            implicit_defs: Vec::new(),
            clobbers: sorted_units(
                view("xmm4")
                    .units
                    .iter()
                    .chain(&view("xmm5").units)
                    .chain(
                        (key == crate::X86_64_IEEE_FLOAT_TERNARY)
                            .then(|| view("xmm3").units.iter())
                            .into_iter()
                            .flatten(),
                    )
                    .copied(),
            ),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::X86_64_IEEE_FLOAT_CONVERSION_CONTROL,
        operands: vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Def, GPR64),
        ],
        implicit_uses: sorted_units(view("mxcsr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: sorted_units(
            view("xmm4")
                .units
                .iter()
                .chain(&view("xmm5").units)
                .chain(&view("condition_flags").units)
                .copied(),
        ),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::X86_64_SCALAR_FLOAT_BINARY_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, VECTOR128),
        ],
        implicit_uses: sorted_units(view("mxcsr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::X86_64_SCALAR_FLOAT_UNARY_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Def, VECTOR128),
        ],
        implicit_uses: sorted_units(view("mxcsr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: crate::X86_64_SCALAR_FLOAT_COMPARE_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, GPR64),
        ],
        implicit_uses: sorted_units(view("mxcsr").units.iter().copied()),
        implicit_defs: Vec::new(),
        clobbers: sorted_units(view("xmm4").units.iter().copied()),
    });
    for (key, inputs) in [
        (crate::X86_64_FLOAT_RESULT_TRAPPING, 1),
        (crate::X86_64_FLOAT_RESULT_SATURATING, 2),
    ] {
        let scratch: &[&str] = if inputs == 1 {
            &["xmm3", "condition_flags"]
        } else {
            &["xmm3", "xmm4", "condition_flags"]
        };
        let mut operands = (0..inputs)
            .map(|position| allocatable(position, Access::Use, GPR64))
            .collect::<Vec<_>>();
        operands.push(allocatable(inputs, Access::Def, GPR64));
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
    mixed_calls::append_constraints(&mut constraints, model);
    mixed_calls::append_normalized_foreign_constraints(&mut constraints, model);
    super::system_calls::append_constraints(&mut constraints, model);
    float_scalar_calls::append_constraints(&mut constraints, model);
    indirect_results::append_constraints(&mut constraints, model);
    let xmm0_xmm1 = sorted_units(
        view("xmm0")
            .units
            .iter()
            .chain(&view("xmm1").units)
            .copied(),
    );
    let xmm0_xmm1_xmm2 = sorted_units(
        view("xmm0")
            .units
            .iter()
            .chain(&view("xmm1").units)
            .chain(&view("xmm2").units)
            .copied(),
    );
    let xmm0 = sorted_units(view("xmm0").units.iter().copied());
    for (key, operands, clobbers) in [
        (
            X86_64_PACKED_ADD_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SUB_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SHUFFLE_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SHUFFLE_GENERAL_I16X8,
            super::operand_lane(4, 3),
            xmm0_xmm1_xmm2.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_I16X8,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_WIDEN_U8X8_TO_I16X8,
            super::operand_lane(2, 2),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_WIDEN_U8X4_TO_I16X8,
            super::operand_lane(2, 2),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_ADD_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MIN_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPGT_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_BIT_AND_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_BIT_ANDNOT_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_ADD_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_WIDEN_I16X4_TO_I32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4,
            super::operand_lane(2, 2),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_UDOT_U8X16_TO_U32X4,
            super::operand_lane(3, 3),
            merged_units(xmm0_xmm1_xmm2.clone(), &["xmm3", "xmm4"]),
        ),
        (
            X86_64_PACKED_TBL_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPEQ_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SUB_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MIN_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MAX_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPEQ_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPGT_I32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_DIV_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_ADD_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SUB_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_DIV_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPEQ_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPLT_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPLE_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPEQ_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPLT_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPLE_F64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_HIGH_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_ADD_U64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SUB_U64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MAX_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPEQ_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_ADD_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_SUB_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_ADD_I8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_SUB_I8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_ADD_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_SUB_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_ADD_U16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SATURATING_SUB_U16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MIN_I8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MAX_I8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MIN_U16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MAX_U16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MIN_I32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MAX_I32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MIN_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MAX_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_AVG_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_AVG_U16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_HIGH_U16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPEQ_U64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPGT_I64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CMPGT_I8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_BIT_AND_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MOVEMASK_U8X16,
            super::operand_lane(3, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_LEFT_U32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_I32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_LEFT_I16X8,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_LEFT_U64X2,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_BIT_AND_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_BIT_ANDNOT_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_I32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SUB_I32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_BIT_XOR_U64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_CLMUL_STEP_U64X2,
            super::operand_lane(3, 3),
            xmm0_xmm1_xmm2.clone(),
        ),
        (
            X86_64_PACKED_BIT_XOR_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_ABS_DIFF_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1_xmm2.clone(),
        ),
        (
            X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8,
            super::operand_lane(3, 3),
            xmm0_xmm1_xmm2.clone(),
        ),
        (
            X86_64_PACKED_BIT_OR_U8X16,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_BIT_OR_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_ADD_U32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_SUB_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_MUL_F32X4,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_FMA_F32X4,
            super::operand_lane(4, 4),
            xmm0_xmm1_xmm2.clone(),
        ),
        (
            X86_64_PACKED_FMA_F64X2,
            super::operand_lane(4, 4),
            xmm0_xmm1_xmm2.clone(),
        ),
        (
            X86_64_PACKED_ABS_I16X8,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_ABS_I8X16,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_ABS_I32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (
            X86_64_PACKED_SQRT_F32X4,
            super::operand_lane(2, 2),
            xmm0.clone(),
        ),
        (X86_64_PACKED_SQRT_F64X2, super::operand_lane(2, 2), xmm0),
        (
            X86_64_PACKED_CONCAT_U8X8,
            super::operand_lane(3, 3),
            xmm0_xmm1.clone(),
        ),
        (
            X86_64_PACKED_DEINTERLEAVE3_U8X16,
            super::operand_lane(2, 2),
            merged_units(
                xmm0_xmm1_xmm2.clone(),
                &["rax", "r10", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"],
            ),
        ),
        (
            X86_64_PACKED_INTERLEAVE3_U8X16,
            super::operand_lane(2, 2),
            merged_units(
                xmm0_xmm1_xmm2.clone(),
                &["rax", "r10", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"],
            ),
        ),
        (
            X86_64_PACKED_DEINTERLEAVE4_U8X16,
            super::operand_lane(2, 2),
            merged_units(xmm0_xmm1_xmm2.clone(), &["xmm3", "xmm4", "xmm5"]),
        ),
        (
            X86_64_PACKED_INTERLEAVE4_U8X16,
            super::operand_lane(2, 2),
            merged_units(xmm0_xmm1_xmm2.clone(), &["xmm3", "xmm4", "xmm5"]),
        ),
        (
            X86_64_PACKED_INTERLEAVE4_U8X8,
            super::operand_lane(2, 2),
            merged_units(xmm0_xmm1_xmm2.clone(), &["xmm3", "xmm4", "xmm5"]),
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers,
        });
    }
    for (key, operands) in [
        (
            X86_64_PACKED_LOAD_128,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_STORE_128,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_LOAD_64_ZERO_EXTEND,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_STORE_64,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_LOAD_32_ZERO_EXTEND,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_STORE_32,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MATERIALIZE_ZERO,
            vec![allocatable(0, Access::Def, VECTOR128)],
        ),
        (
            X86_64_PACKED_FROM_GPR64_ZERO_EXTEND,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_TO_GPR64,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, GPR64),
            ],
        ),
        (
            X86_64_PACKED_HIGH_TO_GPR64,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, GPR64),
            ],
        ),
        (
            X86_64_PACKED_FROM_GPR64_PAIR,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, GPR64),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ADD_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SUB_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHUFFLE_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ADD_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MIN_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPGT_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_AND_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_ANDNOT_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ABS_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ABS_I8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ABS_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SQRT_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SQRT_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ADD_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                super::early_clobber(allocatable(1, Access::Def, VECTOR128)),
            ],
        ),
        (
            X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_TBL_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
            ],
        ),
        (
            X86_64_PACKED_CMPEQ_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SUB_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MIN_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MAX_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPEQ_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPGT_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_DIV_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ADD_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SUB_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_DIV_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPEQ_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPLT_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPLE_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPEQ_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPLT_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPLE_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_HIGH_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ADD_U64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SUB_U64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MAX_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPEQ_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_ADD_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_SUB_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_ADD_I8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_SUB_I8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_ADD_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_SUB_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_ADD_U16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SATURATING_SUB_U16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MIN_I8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MAX_I8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MIN_U16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MAX_U16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MIN_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MAX_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MIN_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MAX_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_AVG_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_AVG_U16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_HIGH_U16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPEQ_U64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPGT_I64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CMPGT_I8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_AND_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_LEFT_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_LEFT_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_LEFT_U64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_AND_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_ANDNOT_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SUB_I32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_XOR_U64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_XOR_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_OR_U8X16_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_BIT_OR_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_ADD_U32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_SUB_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_MUL_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_FMA_F32X4_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Use, VECTOR128),
                allocatable(3, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_FMA_F64X2_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Use, VECTOR128),
                allocatable(3, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_COPY_128_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_CONCAT_U8X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Def, VECTOR128),
            ],
        ),
        (
            X86_64_PACKED_LOAD_256,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Def, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_STORE_256,
            vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_COPY_256_REG,
            vec![
                allocatable(0, Access::Use, VECTOR256),
                allocatable(1, Access::Def, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_SPLAT_F32X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR128),
                allocatable(1, Access::Def, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_ADD_F32X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR256),
                allocatable(1, Access::Use, VECTOR256),
                allocatable(2, Access::Def, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_SUB_F32X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR256),
                allocatable(1, Access::Use, VECTOR256),
                allocatable(2, Access::Def, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_MUL_F32X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR256),
                allocatable(1, Access::Use, VECTOR256),
                allocatable(2, Access::Def, VECTOR256),
            ],
        ),
        (
            X86_64_PACKED_FMA_F32X8_REG,
            vec![
                allocatable(0, Access::Use, VECTOR256),
                allocatable(1, Access::Use, VECTOR256),
                allocatable(2, Access::Use, VECTOR256),
                allocatable(3, Access::Def, VECTOR256),
            ],
        ),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
        });
    }
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_HSUM_F32X8_TO_F32_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR256),
            allocatable(1, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: xmm0_xmm1.clone(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_VZEROUPPER,
        operands: Vec::new(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: super::ymm_high_units(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_ABS_DIFF_I16X8_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(xmm0_xmm1.clone(), &["xmm2", "xmm3"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(xmm0_xmm1.clone(), &["xmm2", "xmm3"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(xmm0_xmm1.clone(), &["xmm2", "xmm3", "xmm4"]),
    });
    // The first product stays in the result while the second uses a scratch XMM.
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_CLMUL_STEP_U64X2_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: xmm0_xmm1.clone(),
    });
    // XMM0 holds the discarded bit while XMM1 holds the signed quotient.
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: xmm0_xmm1.clone(),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_BIT_SELECT_I16X8_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Use, VECTOR128),
            allocatable(3, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(xmm0_xmm1.clone(), &["xmm2", "xmm3", "xmm4"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_CLMUL_XOR_U64X2_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Use, VECTOR128),
            allocatable(3, Access::Def, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(xmm0_xmm1, &["xmm2", "xmm3", "xmm4", "xmm5"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
        operands: vec![
            allocatable(0, Access::Use, VECTOR128),
            allocatable(1, Access::Use, VECTOR128),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: sorted_units(view("rax").units.iter().copied()),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
        operands: vec![
            allocatable(0, Access::Use, GPR64),
            super::early_clobber(allocatable(1, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(3, Access::Def, VECTOR128)),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(
            xmm0_xmm1_xmm2.clone(),
            &["rax", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7"],
        ),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
        operands: vec![
            allocatable(0, Access::Use, GPR64),
            super::early_clobber(allocatable(1, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(2, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(3, Access::Def, VECTOR128)),
            super::early_clobber(allocatable(4, Access::Def, VECTOR128)),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(xmm0_xmm1_xmm2.clone(), &["xmm3", "xmm4", "xmm5"]),
    });
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
        operands: vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, VECTOR128),
            allocatable(2, Access::Use, VECTOR128),
            allocatable(3, Access::Use, VECTOR128),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: merged_units(
            xmm0_xmm1_xmm2.clone(),
            &["rax", "r10", "xmm3", "xmm4", "xmm5"],
        ),
    });
    for key in [
        X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
        X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: vec![
                allocatable(0, Access::Use, GPR64),
                allocatable(1, Access::Use, VECTOR128),
                allocatable(2, Access::Use, VECTOR128),
                allocatable(3, Access::Use, VECTOR128),
                allocatable(4, Access::Use, VECTOR128),
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: merged_units(xmm0_xmm1_xmm2.clone(), &["xmm3", "xmm4", "xmm5", "xmm6"]),
        });
    }
    packed_memory::append_constraints(&mut constraints, model);
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_COPY_BYTES,
        super::operand_lane(5, 3),
    ));
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_ZERO_BYTES,
        super::operand_lane(3, 2),
    ));
    for (key, input_count) in [
        (X86_64_LOAD_ENCODED_SCALAR, 2),
        (X86_64_STORE_ENCODED_SCALAR, 3),
    ] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: super::operand_lane(6, input_count),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: view("condition_flags").units.clone(),
        });
    }
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_SCAN_BYTE_SEQUENCE,
        super::operand_lane(5, 2),
    ));
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_COMPARE_BYTE_SEQUENCES,
        super::operand_lane(8, 4),
    ));
    mixed_aggregate_calls::append_constraints(&mut constraints, model);
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        X86_64_ATOMIC_LOAD,
        vec![
            allocatable(0, Access::Use, GPR64),
            super::early_clobber(allocatable(1, Access::Def, GPR64)),
        ],
    ));
    constraints.push(instruction_row(
        RegisterConstraintId(0),
        X86_64_ATOMIC_STORE,
        vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, GPR64),
        ],
    ));
    constraints.push(condition_clobbering_row(
        RegisterConstraintId(0),
        X86_64_ATOMIC_UPDATE,
        vec![
            allocatable(0, Access::Use, GPR64),
            allocatable(1, Access::Use, GPR64),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
        ],
    ));
    constraints.push(RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: X86_64_ATOMIC_BITWISE_UPDATE,
        operands: vec![
            fixed(0, Access::Use, "rdx"),
            fixed(1, Access::Use, "rcx"),
            fixed(2, Access::Def, "r8"),
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: {
            let mut clobbers = view("rax").units.clone();
            clobbers.extend(view("condition_flags").units.iter().copied());
            clobbers.sort_unstable();
            clobbers
        },
    });
    for (key, outputs) in [
        (X86_64_ATOMIC_COMPARE_EXCHANGE, 1),
        (crate::X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE, 2),
    ] {
        let mut operands = vec![
            allocatable(0, Access::Use, GPR64),
            fixed(1, Access::Use, "rax"),
            allocatable(2, Access::Use, GPR64),
        ];
        operands.extend(
            (3..3 + outputs)
                .map(|operand| super::early_clobber(allocatable(operand, Access::Def, GPR64))),
        );
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: {
                let mut clobbers = view("rax").units.clone();
                clobbers.extend(view("condition_flags").units.iter().copied());
                clobbers.sort_unstable();
                clobbers
            },
        });
    }
    for (key, restore) in [
        (crate::X86_64_SAVE_FLOATING_CONTROL, false),
        (crate::X86_64_RESTORE_FLOATING_CONTROL, true),
    ] {
        let mut implicit_uses = view("rsp").units.clone();
        if !restore {
            implicit_uses.extend(view("mxcsr").units.iter().copied());
        }
        implicit_uses.sort_unstable();
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: Vec::new(),
            implicit_uses,
            implicit_defs: if restore {
                view("mxcsr").units.clone()
            } else {
                Vec::new()
            },
            clobbers: Vec::new(),
        });
    }
    for (key, template) in [
        (X86_64_ACCESSOR_READ, X86_64_LOAD32),
        (X86_64_ACCESSOR_WRITE, X86_64_STORE),
    ] {
        let mut row = constraints
            .iter()
            .find(|row| row.key == template)
            .expect("canonical scalar transfer")
            .clone();
        row.key = key;
        constraints.push(row);
    }
    constraints.sort_by_key(|constraint| constraint.key);
    for (id, constraint) in constraints.iter_mut().enumerate() {
        constraint.id =
            RegisterConstraintId(u16::try_from(id).expect("constraint roster fits u16"));
    }
    RegisterConstraintCatalog {
        architecture: Architecture::X86_64,
        required: x86_64_required_register_constraints(),
        constraints,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64RegisterConstraintCatalogValidationError {
    PhysicalModelArchitectureMismatch,
    NonCanonicalPhysicalModel,
    Structural(RegisterConstraintCatalogValidationError),
    TargetSemanticMismatch(RegisterConstraintKey),
}

wire::invalid_error_display!(
    X86_64RegisterConstraintCatalogValidationError,
    "x86-64 register constraint catalog"
);

fn check_x86_64_catalog_model(
    model: &ValidatedPhysicalRegisterModel,
) -> Result<(), X86_64RegisterConstraintCatalogValidationError> {
    if model.model().architecture != Architecture::X86_64 {
        return Err(
            X86_64RegisterConstraintCatalogValidationError::PhysicalModelArchitectureMismatch,
        );
    }
    if model.identity() != canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64RegisterConstraintCatalogValidationError::NonCanonicalPhysicalModel);
    }
    Ok(())
}

pub fn prepare_x86_64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> Result<PreparedRegisterConstraintCatalog, X86_64RegisterConstraintCatalogValidationError> {
    check_x86_64_catalog_model(model)?;
    Ok(canonical_x86_64_register_constraint_catalog().clone())
}

fn canonical_x86_64_register_constraint_catalog() -> &'static PreparedRegisterConstraintCatalog {
    static CANONICAL: std::sync::OnceLock<PreparedRegisterConstraintCatalog> =
        std::sync::OnceLock::new();
    CANONICAL.get_or_init(|| {
        register_model::produce_register_constraint_catalog(
            validated_x86_64_physical_register_model(),
            x86_64_register_constraint_catalog,
        )
    })
}

pub fn validate_x86_64_register_constraint_catalog(
    catalog: RegisterConstraintCatalog,
    model: &ValidatedPhysicalRegisterModel,
) -> Result<PreparedRegisterConstraintCatalog, X86_64RegisterConstraintCatalogValidationError> {
    check_x86_64_catalog_model(model)?;
    let validated = validate_register_constraint_catalog(catalog, model)
        .map_err(X86_64RegisterConstraintCatalogValidationError::Structural)?;
    let canonical = x86_64_register_constraint_catalog_for(model);
    if let Some(key) = register_model::canonical_row_mismatch(validated.catalog(), &canonical) {
        return Err(X86_64RegisterConstraintCatalogValidationError::TargetSemanticMismatch(key));
    }
    Ok(validated)
}

pub fn x86_64_register_constraint_catalog_for(
    model: &ValidatedPhysicalRegisterModel,
) -> std::borrow::Cow<'static, RegisterConstraintCatalog> {
    if model.identity() == canonical_x86_64_physical_register_model_identity() {
        std::borrow::Cow::Borrowed(canonical_x86_64_register_constraint_catalog().catalog())
    } else {
        std::borrow::Cow::Owned(x86_64_register_constraint_catalog(model))
    }
}
