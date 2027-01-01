// Builds and validates the canonical x86-64 instruction and calling-convention
// register constraint catalog.

use super::operation_keys::*;
use crate::register_model::physical_model::{GPR64, VECTOR128, VECTOR256, VECTOR512};
use crate::register_model::{
    X86_64_MICROSOFT_CALL, X86_64_MICROSOFT_RETURN, X86_64_MICROSOFT_RETURN_UNIT,
    X86_64_SYSTEM_V_CALL, X86_64_SYSTEM_V_RETURN, X86_64_SYSTEM_V_RETURN_UNIT,
    canonical_x86_64_physical_register_model_identity, float_scalar_calls, indirect_results,
    mixed_aggregate_calls, mixed_calls, packed_constraints, packed_memory,
    validated_x86_64_physical_register_model, x86_64_microsoft_aggregate_call_keys,
    x86_64_microsoft_aggregate_return_keys, x86_64_microsoft_register_call_keys,
    x86_64_microsoft_register_unit_call_keys, x86_64_system_v_aggregate_call_keys,
    x86_64_system_v_aggregate_return_keys, x86_64_system_v_register_call_keys,
    x86_64_system_v_register_unit_call_keys,
};
use register_model::{
    ConstraintCatalogBuilder, PreservationConvention, RegisterConstraintCatalog,
    RegisterOperandAccess as Access, RegisterOperandConstraint, ValidatedPhysicalRegisterModel,
    complement, finalize_register_constraints, sorted_units,
};
use target::Architecture;

#[derive(Clone, Copy)]
enum OperandRole {
    UseGpr,
    DefGpr,
    EarlyDefGpr,
    UseVec128,
    DefVec128,
    DefVec128TiedLeft,
    UseVec256,
    DefVec256,
    UseVec512,
    DefVec512,
}

const ALL_GPRS: &[&str] = &[
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
    "r15",
];
const ALL_XMMS: &[&str] = &[
    "r10", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
    "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
];
const SYSV_ARGS: &[&str] = &["rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "rax"];
const MICROSOFT_ARGS: &[&str] = &["rcx", "rdx", "r8", "r9"];
const RETURN_REGS: &[&str] = &["rax", "rdx"];

fn role_operands(roles: &[OperandRole]) -> Vec<RegisterOperandConstraint> {
    use OperandRole::*;
    roles
        .iter()
        .enumerate()
        .map(|(index, role)| {
            let operand = u16::try_from(index).expect("operand index fits u16");
            let (access, class, early_clobber) = match role {
                UseGpr => (Access::Use, GPR64, false),
                DefGpr => (Access::Def, GPR64, false),
                EarlyDefGpr => (Access::Def, GPR64, true),
                UseVec128 => (Access::Use, VECTOR128, false),
                DefVec128 | DefVec128TiedLeft => (Access::Def, VECTOR128, false),
                UseVec256 => (Access::Use, VECTOR256, false),
                DefVec256 => (Access::Def, VECTOR256, false),
                UseVec512 => (Access::Use, VECTOR512, false),
                DefVec512 => (Access::Def, VECTOR512, false),
            };
            RegisterOperandConstraint {
                early_clobber,
                tied_to: matches!(role, DefVec128TiedLeft).then_some(0),
                ..RegisterOperandConstraint::allocatable(operand, access, class)
            }
        })
        .collect()
}

pub fn x86_64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> RegisterConstraintCatalog {
    use OperandRole::*;
    let physical = model.model();
    assert_eq!(physical.architecture, Architecture::X86_64);

    let builder = ConstraintCatalogBuilder::new(physical);
    let allocatable = RegisterOperandConstraint::allocatable;
    let flags_units = builder.units(&["condition_flags"]);
    let rsp_units = builder.units(&["rsp"]);
    let rip_units = builder.units(&["rip"]);
    let control_defs = builder.units(&["rsp", "rip"]);
    let rsp_control_flags = builder.units(&["rsp", "control_flags"]);

    let sysv = builder.convention("system-v-amd64");
    let microsoft = builder.convention("microsoft-x64");
    let all_units: Vec<_> = physical.units.iter().map(|unit| unit.id).collect();
    let mut constraints = Vec::with_capacity(1150);

    let push_return = |out: &mut Vec<_>, key, operands| {
        out.push(ConstraintCatalogBuilder::row(
            key,
            operands,
            rsp_units.clone(),
            control_defs.clone(),
            Vec::new(),
        ));
    };
    let push_call = |out: &mut Vec<_>,
                     key,
                     convention: &PreservationConvention,
                     args: &[&str],
                     defs: &[&str]| {
        out.push(ConstraintCatalogBuilder::row(
            key,
            builder.fixed_list(args, defs),
            control_defs.clone(),
            control_defs.clone(),
            builder.call_clobbers(convention, &control_defs, defs),
        ));
    };
    let push_lane = |out: &mut Vec<_>, key, count, inputs, extra_clobbers: &[&str]| {
        let mut clobbers = flags_units.clone();
        for name in extra_clobbers {
            clobbers.extend(builder.view(name).units.iter().copied());
        }
        out.push(ConstraintCatalogBuilder::row(
            key,
            super::operand_lane(count, inputs),
            Vec::new(),
            Vec::new(),
            sorted_units(clobbers),
        ));
    };

    register_model::push_constraint_row_groups! {
        constraints, builder, role_operands;
        // Privileged, descriptor, interrupt, and control rows.
        [X86_64_INTERRUPT_CONTROL] => [], uses ["control_flags"], defs ["control_flags"];
        [X86_64_FLAGS_SNAPSHOT] => [DefGpr], uses ["rflags", "rsp"], clobbers ["r10", "r15"];
        [X86_64_FLAGS_RESTORE] => [UseGpr], uses ["rsp"], defs ["rflags"], clobbers ["r10", "r15"];
        [X86_64_GLOBAL_DESCRIPTOR_TABLE] => [UseGpr], clobbers ["r10"];
        [X86_64_FX_STATE_SAVE] => [UseGpr], uses ["mxcsr"], clobbers ["r10"];
        [X86_64_FX_STATE_RESTORE] => [UseGpr], defs ["mxcsr"], clobbers ALL_XMMS;
        [X86_64_CONTROL_REGISTER_READ] => [DefGpr], clobbers ["r10", "r15"];
        [X86_64_CONTROL_REGISTER_WRITE] => [UseGpr], clobbers ["rax", "r10", "r11", "r15"];
        [X86_64_PORT_WRITE] => [], clobbers ["rax", "rdx", "r10", "r11"];
        [X86_64_CPU_FEATURE_PROBE] => [DefGpr], clobbers ["rax", "rcx", "rdx", "r11", "condition_flags"];
        [X86_64_TIME_STAMP_COUNTER_READ] => [DefGpr], clobbers ["rax", "rdx"];
        [X86_64_SAVE_FLOATING_CONTROL] => [], uses ["rsp", "mxcsr"];
        [X86_64_RESTORE_FLOATING_CONTROL] => [], uses ["rsp"], defs ["mxcsr"];
        [X86_64_FLOAT_RESULT_TRAPPING] => [UseGpr, DefGpr], clobbers ["xmm3", "condition_flags"];
        [X86_64_FLOAT_RESULT_SATURATING] => [UseGpr, UseGpr, DefGpr], clobbers ["xmm3", "xmm4", "condition_flags"];
        [X86_64_MEMORY_FENCE, X86_64_CPU_PAUSE, X86_64_CPU_NOP, X86_64_PROCESSOR_HALT, X86_64_SWAP_GS_BASE,
            X86_64_SOFTWARE_INTERRUPT, X86_64_ATOMIC_FENCE] => [];
        [X86_64_PREFETCH_READ] => [UseGpr];
        [X86_64_COMPARE_I64_ZERO, X86_64_COMPARE_I64_IMMEDIATE, X86_64_COMPARE_MEM_I64_IMMEDIATE]
            => [UseGpr], defs ["condition_flags"];
        [X86_64_COMPARE_I64, X86_64_COMPARE_MEM_I64] => [UseGpr, UseGpr], defs ["condition_flags"];
        [X86_64_PRIVILEGE_INTERRUPT_RETURN] => [UseGpr; 5], uses ["rsp"], defs ["rflags", "rsp"];
        [X86_64_PRIVILEGE_INTERRUPT_RETURN_FULL_CONTEXT]
            => [UseGpr; 6], uses ["rsp"], defs ["rflags", "rsp"], clobbers ALL_GPRS;
        [X86_64_PRIVILEGE_SYSTEM_RETURN] => [UseGpr; 2], defs ["rflags"], clobbers ["rcx", "r10", "r11"];
        [X86_64_PRIVILEGE_SYSTEM_RETURN_FULL_CONTEXT]
            => [UseGpr; 4], uses ["rsp"], defs ["rflags", "rsp"], clobbers ALL_GPRS;
        [X86_64_TASK_REGISTER_READ, X86_64_SEGMENT_SELECTOR_READ, X86_64_MATERIALIZE_I64,
            X86_64_BYTE_LITERAL_IMAGE_ADDRESS] => [DefGpr];
        [X86_64_PORT_REGISTER_READ] => [UseGpr, DefGpr], clobbers ["rax", "rdx", "r10"];
        [X86_64_PORT_REGISTER_WRITE] => [UseGpr, UseGpr], clobbers ["rax", "rdx", "r10", "r11"];
        [X86_64_MODEL_SPECIFIC_READ] => [UseGpr, DefGpr], clobbers ["rax", "rdx", "r10", "r11", "rcx"];
        [X86_64_MODEL_SPECIFIC_WRITE] => [UseGpr, UseGpr], clobbers ["rax", "rdx", "r10", "r11", "rcx"];
        // Control flow, scalar integer, flag, float, frame, hosted, and conversion rows.
        [X86_64_CRASH, X86_64_JUMP] => [], uses ["rip"], defs ["rip"];
        [X86_64_PRIVILEGED_CRASH] => [], uses ["rip"], defs ["rip"], clobbers ["control_flags"];
        [X86_64_CONDITIONAL_BRANCH] => [], uses ["condition_flags", "rip"], defs ["rip"];
        [X86_64_MATERIALIZE_BOOLEAN] => [DefGpr], uses ["condition_flags"];
        [X86_64_SELECT_I64] => [UseGpr, UseGpr, DefGpr], uses ["condition_flags"];
        [X86_64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE] => [DefVec128];
        [X86_64_SCALAR_FLOAT_COMPARE_FLAGS] => [UseVec128, UseVec128], uses ["mxcsr"], defs ["condition_flags"];
        [X86_64_COPY_I64, X86_64_ADD_I64_IMMEDIATE, X86_64_SUBTRACT_I64_IMMEDIATE,
            X86_64_ADDRESS_OFFSET, X86_64_LOAD64, X86_64_LOAD8, X86_64_LOAD16, X86_64_LOAD32,
            X86_64_ACCESSOR_READ] => [UseGpr, DefGpr];
        [X86_64_COUNT_ONES_U64, X86_64_COUNT_ONES_U32]
            => [UseGpr, DefGpr], clobbers ["rax", "rcx", "rdx", "condition_flags"];
        [X86_64_ADD_I64, X86_64_LOAD8_INDEXED, X86_64_SCALED_INDEXED_LOAD, X86_64_LOAD_INDEXED]
            => [UseGpr, UseGpr, DefGpr];
        [X86_64_STORE, X86_64_ACCESSOR_WRITE, X86_64_ATOMIC_STORE] => [UseGpr, UseGpr];
        [X86_64_STORE_INDEXED] => [UseGpr; 3];
        [X86_64_EXTEND_INTEGER_WORD] => [UseGpr, DefGpr], clobbers ["condition_flags"];
        [X86_64_SUBTRACT_I64, X86_64_MULTIPLY_I64, X86_64_ADD_MEM_I64]
            => [UseGpr, UseGpr, DefGpr], clobbers ["condition_flags"];
        [X86_64_SATURATING_SUBTRACT_UNSIGNED, X86_64_SATURATING_ADD_U64, X86_64_ATOMIC_UPDATE]
            => [UseGpr, UseGpr, EarlyDefGpr], clobbers ["condition_flags"];
        [X86_64_SATURATING_ADD_CLAMPED, X86_64_SATURATING_SUBTRACT_CLAMPED,
            X86_64_SATURATING_MULTIPLY_CLAMPED, X86_64_TRAPPING_BINARY]
            => [UseGpr, UseGpr, EarlyDefGpr, EarlyDefGpr], clobbers ["condition_flags"];
        [X86_64_TRAPPING_CONVERT] => [UseGpr, EarlyDefGpr, EarlyDefGpr], clobbers ["condition_flags"];
        // Frame-offset address lowering may touch condition flags, so spills
        // clobber `condition_flags` while leaving `control_flags` intact.
        [X86_64_LOAD8_FRAME, X86_64_LOAD16_FRAME, X86_64_LOAD32_FRAME,
            X86_64_LOAD64_FRAME, X86_64_FRAME_ADDRESS]
            => [DefGpr], uses ["rsp"], clobbers ["condition_flags"];
        [X86_64_STORE64, X86_64_STORE8_FRAME, X86_64_STORE16_FRAME, X86_64_STORE32_FRAME]
            => [UseGpr, EarlyDefGpr], uses ["rsp"], clobbers ["condition_flags"];
        [X86_64_PACKED_LOAD_256_FRAME] => [DefVec256], uses ["rsp"];
        [X86_64_PACKED_STORE_256_FRAME] => [UseVec256], uses ["rsp"];
        [X86_64_PACKED_LOAD_512_FRAME] => [DefVec512], uses ["rsp"];
        [X86_64_PACKED_STORE_512_FRAME] => [UseVec512], uses ["rsp"];
        [X86_64_PACKED_LOAD_128_FRAME, X86_64_LOAD_FLOAT64_FRAME]
            => [DefVec128, DefGpr], uses ["rsp"], clobbers ["condition_flags"];
        [X86_64_PACKED_STORE_128_FRAME, X86_64_STORE_FLOAT64_FRAME]
            => [UseVec128, DefGpr], uses ["rsp"], clobbers ["condition_flags"];
        [X86_64_HOSTED_WRITE_BYTE_I32]
            => [UseGpr], uses ["rsp", "rip"], clobbers ["rax", "rdi", "rsi", "rdx", "rcx", "r11", "rflags"];
        [X86_64_HOSTED_EXIT_PROCESS_I32]
            => [UseGpr], uses ["rip"], clobbers ["rax", "rdi", "rcx", "r11", "rflags"];
        [X86_64_FLOAT32_TO_BITS, X86_64_FLOAT64_TO_BITS] => [UseVec128, DefGpr];
        [X86_64_BITS_TO_FLOAT32, X86_64_BITS_TO_FLOAT64] => [UseGpr, DefVec128];
        [X86_64_COPY_FLOAT64] => [UseVec128, DefVec128];
        [X86_64_IEEE_FLOAT_ARITHMETIC] => [UseGpr, UseGpr, DefGpr], uses ["mxcsr"], clobbers ["xmm4", "xmm5"];
        [X86_64_IEEE_FLOAT_DIRECTED_BINARY]
            => [UseGpr, UseGpr, DefGpr], uses ["mxcsr", "rsp"], clobbers ["xmm4", "xmm5"];
        [X86_64_IEEE_FLOAT_DIRECTED_UNARY]
            => [UseGpr, DefGpr], uses ["mxcsr", "rsp"], clobbers ["xmm4", "xmm5"];
        [X86_64_IEEE_FLOAT_UNARY] => [UseGpr, DefGpr], uses ["mxcsr"], clobbers ["xmm4", "xmm5"];
        [X86_64_IEEE_FLOAT_TERNARY]
            => [UseGpr, UseGpr, UseGpr, DefGpr], uses ["mxcsr"], clobbers ["xmm3", "xmm4", "xmm5"];
        [X86_64_IEEE_FLOAT_CONVERSION_CONTROL]
            => [UseGpr, DefGpr], uses ["mxcsr"], clobbers ["xmm4", "xmm5", "condition_flags"];
        [X86_64_SCALAR_FLOAT_BINARY_REG] => [UseVec128, UseVec128, DefVec128TiedLeft], uses ["mxcsr"];
        [X86_64_SCALAR_FLOAT_UNARY_REG] => [UseVec128, DefVec128], uses ["mxcsr"];
        [X86_64_SCALAR_FLOAT_COMPARE_REG]
            => [UseVec128, UseVec128, DefGpr], uses ["mxcsr"], clobbers ["condition_flags"];
        [X86_64_ATOMIC_LOAD] => [UseGpr, EarlyDefGpr];
    }

    for (key, uses, defs, has_stack_flags, clobbers) in [
        (
            X86_64_TASK_REGISTER_ACTIVATE,
            &["rdi", "rsi", "rdx", "rcx", "r8"][..],
            &["rax"][..],
            true,
            &["r9", "r10", "r11", "condition_flags"][..],
        ),
        (
            X86_64_INSTALLED_INTERRUPT_CPU_CHECK,
            &["rdi", "rsi", "rcx"],
            &["rax"],
            true,
            &["r9", "r10", "r11", "condition_flags"],
        ),
        (
            X86_64_INSTALLED_INTERRUPT_TASK_COMMIT,
            &["rdi", "rsi", "rcx"],
            &[],
            true,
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
        ),
        (
            X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION,
            &["rdi", "rcx"],
            &[],
            false,
            &["rax"],
        ),
        (
            X86_64_CODE_SEGMENT_RELOAD,
            &["rdi", "rdx", "rcx", "r8"],
            &["rax"],
            true,
            &["r9", "r10", "condition_flags"],
        ),
        (
            X86_64_DATA_SEGMENT_RELOAD,
            &["rdi", "rdx", "rcx", "r8"],
            &["rax"],
            true,
            &["rcx", "rdx", "r8", "r9", "r10", "r11", "condition_flags"],
        ),
    ] {
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            builder.fixed_list(uses, defs),
            if has_stack_flags {
                rsp_control_flags.clone()
            } else {
                Vec::new()
            },
            Vec::new(),
            builder.units(clobbers),
        ));
    }

    for (key, convention, args) in [
        (X86_64_SYSTEM_V_CALL, sysv, &SYSV_ARGS[..6]),
        (X86_64_MICROSOFT_CALL, microsoft, MICROSOFT_ARGS),
    ] {
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            builder.fixed_list(args, &["rax"]),
            rsp_units.clone(),
            control_defs.clone(),
            builder.call_clobbers(convention, &control_defs, &["rax"]),
        ));
    }
    for key in [X86_64_SYSTEM_V_RETURN, X86_64_MICROSOFT_RETURN] {
        push_return(
            &mut constraints,
            key,
            vec![builder.fixed(0, Access::Use, "rax")],
        );
    }
    for key in [X86_64_SYSTEM_V_RETURN_UNIT, X86_64_MICROSOFT_RETURN_UNIT] {
        push_return(&mut constraints, key, Vec::new());
    }
    // Linux x86-64 `syscall`: `rax` carries the syscall number in and the
    // return value out; `r10` takes the 4th argument because hardware
    // overwrites `rcx` (saved `rip`) and `r11` (saved `rflags`).
    constraints.push(ConstraintCatalogBuilder::row(
        X86_64_LINUX_SYSTEM_CALL,
        ["rax", "rdi", "rsi", "rdx", "r10", "r8", "r9"]
            .into_iter()
            .enumerate()
            .map(|(operand, name)| {
                builder.fixed(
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
        rip_units.clone(),
        rip_units,
        builder.units(&["rcx", "r11", "rflags"]),
    ));
    constraints.push(ConstraintCatalogBuilder::row(
        X86_64_INLINE_ASSEMBLY_DEFAULT,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        complement(&all_units, &control_defs, &[]),
    ));

    for key in [
        X86_64_REMAINDER_I64,
        X86_64_DIVIDE_I64,
        X86_64_REMAINDER_U64,
        X86_64_SATURATING_MULTIPLY_U64,
        X86_64_TRAPPING_FIXED_PAIR,
    ] {
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            builder.fixed_list(&["rax", "rcx"], &["rax", "rdx"]),
            Vec::new(),
            Vec::new(),
            flags_units.clone(),
        ));
    }
    // The baseline shift reads CL after the input has been copied to the
    // destination. Keep that destination distinct from the live count.
    for (key, extra_early_def) in [(X86_64_SHIFT_I64, false), (X86_64_TRAPPING_SHIFT, true)] {
        let mut operands = vec![
            allocatable(0, Access::Use, GPR64),
            builder.fixed(1, Access::Use, "rcx"),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
        ];
        if extra_early_def {
            operands.push(super::early_clobber(allocatable(3, Access::Def, GPR64)));
        }
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            operands,
            Vec::new(),
            Vec::new(),
            flags_units.clone(),
        ));
    }
    let divide_clobbers = builder.units(&["rdx", "condition_flags"]);
    for key in [X86_64_DIVIDE_U64, X86_64_SATURATING_DIVIDE_SIGNED] {
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            vec![
                builder.fixed(0, Access::Use, "rax"),
                allocatable(1, Access::Use, GPR64),
                builder.fixed(2, Access::Def, "rax"),
                builder.fixed(3, Access::Use, "rdx"),
            ],
            Vec::new(),
            Vec::new(),
            divide_clobbers.clone(),
        ));
    }

    // Calling convention families.
    for (arity, key) in x86_64_system_v_register_call_keys().into_iter().enumerate() {
        push_call(&mut constraints, key, sysv, &SYSV_ARGS[..arity], &["rax"]);
    }
    for (ordinal, key) in x86_64_system_v_aggregate_call_keys()
        .into_iter()
        .enumerate()
    {
        let arity = ordinal % (SYSV_ARGS.len() + 1);
        let fragments = ordinal / (SYSV_ARGS.len() + 1) + 1;
        push_call(
            &mut constraints,
            key,
            sysv,
            &SYSV_ARGS[..arity],
            &RETURN_REGS[..fragments],
        );
    }
    for (ordinal, key) in x86_64_system_v_aggregate_return_keys()
        .into_iter()
        .enumerate()
    {
        push_return(
            &mut constraints,
            key,
            builder.fixed_list(&RETURN_REGS[..ordinal + 1], &[]),
        );
    }
    for ((arity, key), aggregate_key) in x86_64_microsoft_register_call_keys()
        .into_iter()
        .enumerate()
        .zip(x86_64_microsoft_aggregate_call_keys())
    {
        push_call(
            &mut constraints,
            key,
            microsoft,
            &MICROSOFT_ARGS[..arity],
            &["rax"],
        );
        push_call(
            &mut constraints,
            aggregate_key,
            microsoft,
            &MICROSOFT_ARGS[..arity],
            &["rax"],
        );
    }
    push_return(
        &mut constraints,
        x86_64_microsoft_aggregate_return_keys()[0],
        vec![builder.fixed(0, Access::Use, "rax")],
    );
    for (arity, unit_key) in x86_64_system_v_register_unit_call_keys()
        .into_iter()
        .enumerate()
    {
        push_call(&mut constraints, unit_key, sysv, &SYSV_ARGS[..arity], &[]);
    }
    for (arity, unit_key) in x86_64_microsoft_register_unit_call_keys()
        .into_iter()
        .enumerate()
    {
        push_call(
            &mut constraints,
            unit_key,
            microsoft,
            &MICROSOFT_ARGS[..arity],
            &[],
        );
    }

    mixed_calls::append_constraints(&mut constraints, model);
    mixed_calls::append_normalized_foreign_constraints(&mut constraints, model);
    super::system_calls::append_constraints(&mut constraints, model);
    float_scalar_calls::append_constraints(&mut constraints, model);
    indirect_results::append_constraints(&mut constraints, model);
    super::vector_calls::append_constraints(&mut constraints, model);
    packed_constraints::append_constraints(&mut constraints, model);
    packed_memory::append_constraints(&mut constraints, model);

    // Bulk-byte, encoded-scalar, and atomic rows.
    for (key, count, inputs, extra) in [
        (X86_64_STREAMING_COPY, 5, 3, &["xmm0", "xmm1"][..]),
        (X86_64_COPY_BYTES, 5, 3, &[][..]),
        (X86_64_VECTOR_COPY_BYTES, 5, 3, &["ymm0"][..]),
        (X86_64_ZERO_BYTES, 3, 2, &[][..]),
        (X86_64_VECTOR_ZERO_BYTES, 3, 2, &["ymm0"][..]),
        (X86_64_LOAD_ENCODED_SCALAR, 6, 2, &[][..]),
        (X86_64_STORE_ENCODED_SCALAR, 6, 3, &[][..]),
        (X86_64_SCAN_BYTE_SEQUENCE, 5, 2, &[][..]),
        (X86_64_COMPARE_BYTE_SEQUENCES, 8, 4, &[][..]),
    ] {
        push_lane(&mut constraints, key, count, inputs, extra);
    }
    mixed_aggregate_calls::append_constraints(&mut constraints, model);
    constraints.push(ConstraintCatalogBuilder::row(
        X86_64_ATOMIC_BITWISE_UPDATE,
        builder.fixed_list(&["rdx", "rcx"], &["r8"]),
        Vec::new(),
        Vec::new(),
        builder.units(&["rax", "condition_flags"]),
    ));
    // `lock cmpxchg16b` pins the expected 128-bit value in `rdx:rax` and the
    // desired value in `rcx:rbx`, clobbering `rax`, `rdx`, and condition flags.
    constraints.push(ConstraintCatalogBuilder::row(
        X86_64_ATOMIC_COMPARE_EXCHANGE_WIDE,
        vec![
            allocatable(0, Access::Use, GPR64),
            builder.fixed(1, Access::Use, "rax"),
            builder.fixed(2, Access::Use, "rdx"),
            builder.fixed(3, Access::Use, "rbx"),
            builder.fixed(4, Access::Use, "rcx"),
            super::early_clobber(allocatable(5, Access::Def, GPR64)),
            super::early_clobber(allocatable(6, Access::Def, GPR64)),
        ],
        Vec::new(),
        Vec::new(),
        builder.units(&["rax", "rdx", "condition_flags"]),
    ));
    for (key, outputs) in [
        (X86_64_ATOMIC_COMPARE_EXCHANGE, 1),
        (X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE, 2),
    ] {
        let mut operands = vec![
            allocatable(0, Access::Use, GPR64),
            builder.fixed(1, Access::Use, "rax"),
            allocatable(2, Access::Use, GPR64),
        ];
        operands.extend(
            (3..3 + outputs)
                .map(|operand| super::early_clobber(allocatable(operand, Access::Def, GPR64))),
        );
        constraints.push(ConstraintCatalogBuilder::row(
            key,
            operands,
            Vec::new(),
            Vec::new(),
            builder.units(&["rax", "condition_flags"]),
        ));
    }

    finalize_register_constraints(&mut constraints);
    RegisterConstraintCatalog {
        architecture: Architecture::X86_64,
        required: x86_64_required_register_constraints(),
        constraints,
    }
}

register_model::isa_register_constraint_catalog_plumbing! {
    error: X86_64RegisterConstraintCatalogValidationError,
    semantic_variant: TargetSemanticMismatch,
    label: "x86-64",
    architecture: Architecture::X86_64,
    validated_model: validated_x86_64_physical_register_model,
    canonical_identity: canonical_x86_64_physical_register_model_identity,
    build: x86_64_register_constraint_catalog,
    prepare: prepare_x86_64_register_constraint_catalog,
    canonical: canonical_x86_64_register_constraint_catalog,
    validate: validate_x86_64_register_constraint_catalog,
    catalog_for: x86_64_register_constraint_catalog_for,
}
