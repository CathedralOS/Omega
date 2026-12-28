// Builds and validates the canonical x86-64 instruction and calling-convention register constraint catalog.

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
    PreparedRegisterConstraintCatalog, PreservationConvention, RegisterConstraintCatalog,
    RegisterConstraintCatalogValidationError, RegisterConstraintId, RegisterConstraintKey,
    RegisterInstructionConstraint, RegisterOperandAccess as Access, RegisterOperandConstraint,
    ValidatedPhysicalRegisterModel, complement, sorted_units, validate_register_constraint_catalog,
};
use target::Architecture;

#[derive(Clone, Copy)]
enum OperandRole {
    UseGpr,
    DefGpr,
    EarlyDefGpr,
    UseVec128,
    DefVec128,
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

pub fn x86_64_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
) -> RegisterConstraintCatalog {
    use OperandRole::*;
    let physical = model.model();
    assert_eq!(physical.architecture, Architecture::X86_64);

    let mut view_index: Vec<(&str, usize)> = physical
        .views
        .iter()
        .enumerate()
        .map(|(index, entry)| (entry.name.as_ref(), index))
        .collect();
    if !view_index.is_sorted_by_key(|&(name, _)| name) {
        view_index.sort_unstable_by_key(|&(name, _)| name);
    }
    let view = |name: &str| {
        let position = view_index
            .binary_search_by_key(&name, |&(entry_name, _)| entry_name)
            .unwrap_or_else(|_| panic!("validated x86-64 model must define {name}"));
        &physical.views[view_index[position].1]
    };
    let units = |names: &[&str]| {
        sorted_units(
            names
                .iter()
                .flat_map(|name| view(name).units.iter().copied()),
        )
    };
    let fixed = |operand: u16, access: Access, name: &str| {
        RegisterOperandConstraint::fixed(operand, access, view(name))
    };
    let fixed_list = |uses: &[&str], defs: &[&str]| {
        uses.iter()
            .enumerate()
            .map(|(index, name)| fixed(index as u16, Access::Use, name))
            .chain(
                defs.iter()
                    .enumerate()
                    .map(|(index, name)| fixed((uses.len() + index) as u16, Access::Def, name)),
            )
            .collect::<Vec<_>>()
    };
    let allocatable = RegisterOperandConstraint::allocatable;
    let role_ops = |roles: &[OperandRole]| -> Vec<RegisterOperandConstraint> {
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
                    DefVec128 => (Access::Def, VECTOR128, false),
                    UseVec256 => (Access::Use, VECTOR256, false),
                    DefVec256 => (Access::Def, VECTOR256, false),
                    UseVec512 => (Access::Use, VECTOR512, false),
                    DefVec512 => (Access::Def, VECTOR512, false),
                };
                RegisterOperandConstraint {
                    early_clobber,
                    ..allocatable(operand, access, class)
                }
            })
            .collect()
    };
    let convention = |name: &str| {
        physical
            .convention_named(name)
            .unwrap_or_else(|| panic!("validated x86-64 model must define {name}"))
    };

    let flags_units = units(&["condition_flags"]);
    let rsp_units = units(&["rsp"]);
    let rip_units = units(&["rip"]);
    let control_defs = units(&["rsp", "rip"]);
    let control_flags_units = units(&["control_flags"]);
    let mxcsr_units = units(&["mxcsr"]);
    let rflags_units = units(&["rflags"]);
    let rsp_control_flags = units(&["rsp", "control_flags"]);
    let rflags_rsp = units(&["rflags", "rsp"]);
    // Exclude control registers (`rsp`/`rip`) and explicit `Def` return units
    // from `caller_saved` so post-state validation never sees a unit both
    // defined and clobbered on the same call row.
    let call_clobbers = |convention: &PreservationConvention, defs: &[&str]| {
        let def_write_units: Vec<&[register_model::RegisterUnitId]> = defs
            .iter()
            .map(|name| view(name).write_units.as_slice())
            .collect();
        convention
            .caller_saved
            .iter()
            .copied()
            .filter(|unit| {
                !control_defs.contains(unit)
                    && !def_write_units
                        .iter()
                        .any(|write_units| write_units.contains(unit))
            })
            .collect::<Vec<_>>()
    };

    let sysv = convention("system-v-amd64");
    let microsoft = convention("microsoft-x64");
    let all_units: Vec<_> = physical.units.iter().map(|unit| unit.id).collect();
    let mut constraints = Vec::with_capacity(1150);
    let row =
        |key, operands, implicit_uses, implicit_defs, clobbers| RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses,
            implicit_defs,
            clobbers,
        };
    let push =
        |out: &mut Vec<_>, key, operands, uses: &[&str], defs: &[&str], clobbers: &[&str]| {
            out.push(row(
                key,
                operands,
                units(uses),
                units(defs),
                units(clobbers),
            ));
        };
    let push_group = |out: &mut Vec<_>,
                      keys: &[RegisterConstraintKey],
                      roles: &[OperandRole],
                      uses: &[register_model::RegisterUnitId],
                      defs: &[register_model::RegisterUnitId],
                      clobbers: &[register_model::RegisterUnitId]| {
        for &key in keys {
            out.push(row(
                key,
                role_ops(roles),
                uses.to_vec(),
                defs.to_vec(),
                clobbers.to_vec(),
            ));
        }
    };
    let push_flags_clobber = |out: &mut Vec<_>, key, roles: &[OperandRole]| {
        out.push(row(
            key,
            role_ops(roles),
            Vec::new(),
            Vec::new(),
            flags_units.clone(),
        ));
    };
    let push_return = |out: &mut Vec<_>, key, operands| {
        out.push(row(
            key,
            operands,
            rsp_units.clone(),
            control_defs.clone(),
            Vec::new(),
        ));
    };
    let push_call = |out: &mut Vec<_>, key, convention, args: &[&str], defs: &[&str]| {
        out.push(row(
            key,
            fixed_list(args, defs),
            control_defs.clone(),
            control_defs.clone(),
            call_clobbers(convention, defs),
        ));
    };
    let push_fixed_rax_pair = |out: &mut Vec<_>, key| {
        out.push(row(
            key,
            fixed_list(&["rax", "rcx"], &["rax", "rdx"]),
            Vec::new(),
            Vec::new(),
            flags_units.clone(),
        ));
    };
    let push_lane = |out: &mut Vec<_>, key, count, inputs, extra_clobbers: &[&str]| {
        let mut clobbers = flags_units.clone();
        for name in extra_clobbers {
            clobbers.extend(view(name).units.iter().copied());
        }
        out.push(row(
            key,
            super::operand_lane(count, inputs),
            Vec::new(),
            Vec::new(),
            sorted_units(clobbers),
        ));
    };

    // Privileged, descriptor, interrupt, and control rows.
    push(
        &mut constraints,
        X86_64_INTERRUPT_CONTROL,
        Vec::new(),
        &["control_flags"],
        &["control_flags"],
        &[],
    );
    push_group(
        &mut constraints,
        &[
            X86_64_MEMORY_FENCE,
            X86_64_CPU_PAUSE,
            X86_64_PROCESSOR_HALT,
            X86_64_SWAP_GS_BASE,
            X86_64_SOFTWARE_INTERRUPT,
            X86_64_ATOMIC_FENCE,
        ],
        &[],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_PREFETCH_READ],
        &[UseGpr],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[
            X86_64_COMPARE_I64_ZERO,
            X86_64_COMPARE_I64_IMMEDIATE,
            X86_64_COMPARE_MEM_I64_IMMEDIATE,
        ],
        &[UseGpr],
        &[],
        &flags_units,
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_COMPARE_I64, X86_64_COMPARE_MEM_I64],
        &[UseGpr, UseGpr],
        &[],
        &flags_units,
        &[],
    );
    push(
        &mut constraints,
        X86_64_FLAGS_SNAPSHOT,
        role_ops(&[DefGpr]),
        &["rflags", "rsp"],
        &[],
        &["r10", "r15"],
    );
    push(
        &mut constraints,
        X86_64_FLAGS_RESTORE,
        role_ops(&[UseGpr]),
        &["rsp"],
        &["rflags"],
        &["r10", "r15"],
    );
    push(
        &mut constraints,
        X86_64_GLOBAL_DESCRIPTOR_TABLE,
        role_ops(&[UseGpr]),
        &[],
        &[],
        &["r10"],
    );
    push(
        &mut constraints,
        X86_64_FX_STATE_SAVE,
        role_ops(&[UseGpr]),
        &["mxcsr"],
        &[],
        &["r10"],
    );
    push(
        &mut constraints,
        X86_64_FX_STATE_RESTORE,
        role_ops(&[UseGpr]),
        &[],
        &["mxcsr"],
        ALL_XMMS,
    );
    push_group(
        &mut constraints,
        &[X86_64_PRIVILEGE_INTERRUPT_RETURN],
        &[UseGpr; 5],
        &rsp_units,
        &rflags_rsp,
        &[],
    );
    constraints.push(row(
        X86_64_PRIVILEGE_INTERRUPT_RETURN_FULL_CONTEXT,
        role_ops(&[UseGpr; 6]),
        rsp_units.clone(),
        rflags_rsp.clone(),
        units(ALL_GPRS),
    ));
    constraints.push(row(
        X86_64_PRIVILEGE_SYSTEM_RETURN,
        role_ops(&[UseGpr; 2]),
        Vec::new(),
        rflags_units,
        units(&["rcx", "r10", "r11"]),
    ));
    constraints.push(row(
        X86_64_PRIVILEGE_SYSTEM_RETURN_FULL_CONTEXT,
        role_ops(&[UseGpr; 4]),
        rsp_units.clone(),
        rflags_rsp,
        units(ALL_GPRS),
    ));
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
            &["rdi", "rsi", "rcx"][..],
            &["rax"][..],
            true,
            &["r9", "r10", "r11", "condition_flags"][..],
        ),
        (
            X86_64_INSTALLED_INTERRUPT_TASK_COMMIT,
            &["rdi", "rsi", "rcx"][..],
            &[][..],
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
            ][..],
        ),
        (
            X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION,
            &["rdi", "rcx"][..],
            &[][..],
            false,
            &["rax"][..],
        ),
        (
            X86_64_CODE_SEGMENT_RELOAD,
            &["rdi", "rdx", "rcx", "r8"][..],
            &["rax"][..],
            true,
            &["r9", "r10", "condition_flags"][..],
        ),
        (
            X86_64_DATA_SEGMENT_RELOAD,
            &["rdi", "rdx", "rcx", "r8"][..],
            &["rax"][..],
            true,
            &["rcx", "rdx", "r8", "r9", "r10", "r11", "condition_flags"][..],
        ),
    ] {
        constraints.push(row(
            key,
            fixed_list(uses, defs),
            if has_stack_flags {
                rsp_control_flags.clone()
            } else {
                Vec::new()
            },
            Vec::new(),
            units(clobbers),
        ));
    }
    push_group(
        &mut constraints,
        &[
            X86_64_TASK_REGISTER_READ,
            X86_64_SEGMENT_SELECTOR_READ,
            X86_64_MATERIALIZE_I64,
            X86_64_BYTE_LITERAL_IMAGE_ADDRESS,
        ],
        &[DefGpr],
        &[],
        &[],
        &[],
    );
    push(
        &mut constraints,
        X86_64_CONTROL_REGISTER_READ,
        role_ops(&[DefGpr]),
        &[],
        &[],
        &["r10", "r15"],
    );
    push(
        &mut constraints,
        X86_64_CONTROL_REGISTER_WRITE,
        role_ops(&[UseGpr]),
        &[],
        &[],
        &["rax", "r10", "r11", "r15"],
    );
    push(
        &mut constraints,
        X86_64_PORT_WRITE,
        Vec::new(),
        &[],
        &[],
        &["rax", "rdx", "r10", "r11"],
    );
    for (key, read, model_specific) in [
        (X86_64_PORT_REGISTER_READ, true, false),
        (X86_64_PORT_REGISTER_WRITE, false, false),
        (X86_64_MODEL_SPECIFIC_READ, true, true),
        (X86_64_MODEL_SPECIFIC_WRITE, false, true),
    ] {
        let mut scratch = vec!["rax", "rdx", "r10"];
        if !read || model_specific {
            scratch.push("r11");
        }
        if model_specific {
            scratch.push("rcx");
        }
        push(
            &mut constraints,
            key,
            role_ops(&[UseGpr, if read { DefGpr } else { UseGpr }]),
            &[],
            &[],
            &scratch,
        );
    }
    push(
        &mut constraints,
        X86_64_CPU_FEATURE_PROBE,
        role_ops(&[DefGpr]),
        &[],
        &[],
        &["rax", "rcx", "rdx", "r11", "condition_flags"],
    );
    push(
        &mut constraints,
        X86_64_TIME_STAMP_COUNTER_READ,
        role_ops(&[DefGpr]),
        &[],
        &[],
        &["rax", "rdx"],
    );

    // Control flow, calls, returns, syscall, and inline assembly.
    constraints.push(row(
        X86_64_CRASH,
        Vec::new(),
        rip_units.clone(),
        rip_units.clone(),
        Vec::new(),
    ));
    constraints.push(row(
        X86_64_PRIVILEGED_CRASH,
        Vec::new(),
        rip_units.clone(),
        rip_units.clone(),
        control_flags_units,
    ));
    constraints.push(row(
        X86_64_JUMP,
        Vec::new(),
        rip_units.clone(),
        rip_units.clone(),
        Vec::new(),
    ));
    constraints.push(row(
        X86_64_CONDITIONAL_BRANCH,
        Vec::new(),
        units(&["condition_flags", "rip"]),
        rip_units.clone(),
        Vec::new(),
    ));
    for (key, convention, args) in [
        (X86_64_SYSTEM_V_CALL, sysv, &SYSV_ARGS[..6]),
        (X86_64_MICROSOFT_CALL, microsoft, MICROSOFT_ARGS),
    ] {
        constraints.push(row(
            key,
            fixed_list(args, &["rax"]),
            rsp_units.clone(),
            control_defs.clone(),
            call_clobbers(convention, &["rax"]),
        ));
    }
    push_return(
        &mut constraints,
        X86_64_SYSTEM_V_RETURN,
        vec![fixed(0, Access::Use, "rax")],
    );
    push_return(
        &mut constraints,
        X86_64_MICROSOFT_RETURN,
        vec![fixed(0, Access::Use, "rax")],
    );
    push_return(&mut constraints, X86_64_SYSTEM_V_RETURN_UNIT, Vec::new());
    push_return(&mut constraints, X86_64_MICROSOFT_RETURN_UNIT, Vec::new());
    // Linux x86-64 `syscall`: `rax` carries the syscall number in and the
    // return value out; `r10` takes the 4th argument because hardware
    // overwrites `rcx` (saved `rip`) and `r11` (saved `rflags`).
    constraints.push(row(
        X86_64_LINUX_SYSTEM_CALL,
        ["rax", "rdi", "rsi", "rdx", "r10", "r8", "r9"]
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
        rip_units.clone(),
        rip_units.clone(),
        units(&["rcx", "r11", "rflags"]),
    ));
    constraints.push(row(
        X86_64_INLINE_ASSEMBLY_DEFAULT,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        complement(&all_units, &control_defs, &[]),
    ));

    // Scalar integer, flag, float, and conversion rows.
    push_group(
        &mut constraints,
        &[X86_64_MATERIALIZE_BOOLEAN],
        &[DefGpr],
        &flags_units,
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_SELECT_I64],
        &[UseGpr, UseGpr, DefGpr],
        &flags_units,
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE],
        &[DefVec128],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_SCALAR_FLOAT_COMPARE_FLAGS],
        &[UseVec128, UseVec128],
        &mxcsr_units,
        &flags_units,
        &[],
    );
    push_group(
        &mut constraints,
        &[
            X86_64_COPY_I64,
            X86_64_ADD_I64_IMMEDIATE,
            X86_64_SUBTRACT_I64_IMMEDIATE,
            X86_64_ADDRESS_OFFSET,
            X86_64_LOAD64,
            X86_64_LOAD8,
            X86_64_LOAD16,
            X86_64_LOAD32,
            X86_64_ACCESSOR_READ,
        ],
        &[UseGpr, DefGpr],
        &[],
        &[],
        &[],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_EXTEND_INTEGER_WORD,
        &[UseGpr, DefGpr],
    );
    push_group(
        &mut constraints,
        &[X86_64_COUNT_ONES_U64, X86_64_COUNT_ONES_U32],
        &[UseGpr, DefGpr],
        &[],
        &[],
        &units(&["rax", "rcx", "rdx", "condition_flags"]),
    );
    push_group(
        &mut constraints,
        &[
            X86_64_ADD_I64,
            X86_64_LOAD8_INDEXED,
            X86_64_SCALED_INDEXED_LOAD,
            X86_64_LOAD_INDEXED,
        ],
        &[UseGpr, UseGpr, DefGpr],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_STORE, X86_64_ACCESSOR_WRITE, X86_64_ATOMIC_STORE],
        &[UseGpr, UseGpr],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_STORE_INDEXED],
        &[UseGpr; 3],
        &[],
        &[],
        &[],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_SUBTRACT_I64,
        &[UseGpr, UseGpr, DefGpr],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_MULTIPLY_I64,
        &[UseGpr, UseGpr, DefGpr],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_ADD_MEM_I64,
        &[UseGpr, UseGpr, DefGpr],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_SATURATING_SUBTRACT_UNSIGNED,
        &[UseGpr, UseGpr, EarlyDefGpr],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_SATURATING_ADD_U64,
        &[UseGpr, UseGpr, EarlyDefGpr],
    );
    for key in [
        X86_64_REMAINDER_I64,
        X86_64_DIVIDE_I64,
        X86_64_REMAINDER_U64,
        X86_64_SATURATING_MULTIPLY_U64,
        X86_64_TRAPPING_FIXED_PAIR,
    ] {
        push_fixed_rax_pair(&mut constraints, key);
    }
    // The baseline shift reads CL after the input has been copied to the
    // destination. Keep that destination distinct from the live count.
    constraints.push(row(
        X86_64_SHIFT_I64,
        vec![
            allocatable(0, Access::Use, GPR64),
            fixed(1, Access::Use, "rcx"),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
        ],
        Vec::new(),
        Vec::new(),
        flags_units.clone(),
    ));
    for key in [X86_64_DIVIDE_U64, X86_64_SATURATING_DIVIDE_SIGNED] {
        constraints.push(row(
            key,
            vec![
                fixed(0, Access::Use, "rax"),
                allocatable(1, Access::Use, GPR64),
                fixed(2, Access::Def, "rax"),
                fixed(3, Access::Use, "rdx"),
            ],
            Vec::new(),
            Vec::new(),
            ["rdx", "condition_flags"]
                .into_iter()
                .flat_map(|name| view(name).units.iter().copied())
                .collect(),
        ));
    }
    for key in [
        X86_64_SATURATING_ADD_CLAMPED,
        X86_64_SATURATING_SUBTRACT_CLAMPED,
        X86_64_SATURATING_MULTIPLY_CLAMPED,
        X86_64_TRAPPING_BINARY,
    ] {
        push_flags_clobber(
            &mut constraints,
            key,
            &[UseGpr, UseGpr, EarlyDefGpr, EarlyDefGpr],
        );
    }
    constraints.push(row(
        X86_64_TRAPPING_SHIFT,
        vec![
            allocatable(0, Access::Use, GPR64),
            fixed(1, Access::Use, "rcx"),
            super::early_clobber(allocatable(2, Access::Def, GPR64)),
            super::early_clobber(allocatable(3, Access::Def, GPR64)),
        ],
        Vec::new(),
        Vec::new(),
        flags_units.clone(),
    ));
    push_flags_clobber(
        &mut constraints,
        X86_64_TRAPPING_CONVERT,
        &[UseGpr, EarlyDefGpr, EarlyDefGpr],
    );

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
            fixed_list(&RETURN_REGS[..ordinal + 1], &[]),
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
        vec![fixed(0, Access::Use, "rax")],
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

    // Frame-offset address lowering may touch condition flags, so spills
    // clobber `condition_flags` while leaving `control_flags` intact.
    push_group(
        &mut constraints,
        &[
            X86_64_LOAD8_FRAME,
            X86_64_LOAD16_FRAME,
            X86_64_LOAD32_FRAME,
            X86_64_LOAD64_FRAME,
            X86_64_FRAME_ADDRESS,
        ],
        &[DefGpr],
        &rsp_units,
        &[],
        &flags_units,
    );
    push_group(
        &mut constraints,
        &[
            X86_64_STORE64,
            X86_64_STORE8_FRAME,
            X86_64_STORE16_FRAME,
            X86_64_STORE32_FRAME,
        ],
        &[UseGpr, EarlyDefGpr],
        &rsp_units,
        &[],
        &flags_units,
    );
    push_group(
        &mut constraints,
        &[X86_64_PACKED_LOAD_256_FRAME],
        &[DefVec256],
        &rsp_units,
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_PACKED_STORE_256_FRAME],
        &[UseVec256],
        &rsp_units,
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_PACKED_LOAD_512_FRAME],
        &[DefVec512],
        &rsp_units,
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_PACKED_STORE_512_FRAME],
        &[UseVec512],
        &rsp_units,
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_PACKED_LOAD_128_FRAME, X86_64_LOAD_FLOAT64_FRAME],
        &[DefVec128, DefGpr],
        &rsp_units,
        &[],
        &flags_units,
    );
    push_group(
        &mut constraints,
        &[X86_64_PACKED_STORE_128_FRAME, X86_64_STORE_FLOAT64_FRAME],
        &[UseVec128, DefGpr],
        &rsp_units,
        &[],
        &flags_units,
    );

    // Hosted runtime, float bitcasts, IEEE float, and scalar float rows.
    constraints.push(row(
        X86_64_HOSTED_WRITE_BYTE_I32,
        role_ops(&[UseGpr]),
        control_defs.clone(),
        Vec::new(),
        units(&["rax", "rdi", "rsi", "rdx", "rcx", "r11", "rflags"]),
    ));
    constraints.push(row(
        X86_64_HOSTED_EXIT_PROCESS_I32,
        role_ops(&[UseGpr]),
        rip_units,
        Vec::new(),
        units(&["rax", "rdi", "rcx", "r11", "rflags"]),
    ));
    push_group(
        &mut constraints,
        &[X86_64_FLOAT32_TO_BITS, X86_64_FLOAT64_TO_BITS],
        &[UseVec128, DefGpr],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_BITS_TO_FLOAT32, X86_64_BITS_TO_FLOAT64],
        &[UseGpr, DefVec128],
        &[],
        &[],
        &[],
    );
    push_group(
        &mut constraints,
        &[X86_64_COPY_FLOAT64],
        &[UseVec128, DefVec128],
        &[],
        &[],
        &[],
    );
    for (key, inputs, directed, ternary) in [
        (X86_64_IEEE_FLOAT_ARITHMETIC, 2, false, false),
        (X86_64_IEEE_FLOAT_DIRECTED_BINARY, 2, true, false),
        (X86_64_IEEE_FLOAT_DIRECTED_UNARY, 1, true, false),
        (X86_64_IEEE_FLOAT_UNARY, 1, false, false),
        (X86_64_IEEE_FLOAT_TERNARY, 3, false, true),
    ] {
        let mut operands: Vec<_> = (0..inputs)
            .map(|index| allocatable(index, Access::Use, GPR64))
            .collect();
        operands.push(allocatable(inputs, Access::Def, GPR64));
        constraints.push(row(
            key,
            operands,
            if directed {
                units(&["mxcsr", "rsp"])
            } else {
                mxcsr_units.clone()
            },
            Vec::new(),
            if ternary {
                units(&["xmm3", "xmm4", "xmm5"])
            } else {
                units(&["xmm4", "xmm5"])
            },
        ));
    }
    constraints.push(row(
        X86_64_IEEE_FLOAT_CONVERSION_CONTROL,
        role_ops(&[UseGpr, DefGpr]),
        mxcsr_units.clone(),
        Vec::new(),
        units(&["xmm4", "xmm5", "condition_flags"]),
    ));
    for (key, roles, clobbers) in [
        (
            X86_64_SCALAR_FLOAT_BINARY_REG,
            &[UseVec128, UseVec128, DefVec128][..],
            Vec::new(),
        ),
        (
            X86_64_SCALAR_FLOAT_UNARY_REG,
            &[UseVec128, DefVec128][..],
            Vec::new(),
        ),
        (
            X86_64_SCALAR_FLOAT_COMPARE_REG,
            &[UseVec128, UseVec128, DefGpr][..],
            flags_units.clone(),
        ),
    ] {
        constraints.push(row(
            key,
            role_ops(roles),
            mxcsr_units.clone(),
            Vec::new(),
            clobbers,
        ));
    }
    push(
        &mut constraints,
        X86_64_FLOAT_RESULT_TRAPPING,
        role_ops(&[UseGpr, DefGpr]),
        &[],
        &[],
        &["xmm3", "condition_flags"],
    );
    push(
        &mut constraints,
        X86_64_FLOAT_RESULT_SATURATING,
        role_ops(&[UseGpr, UseGpr, DefGpr]),
        &[],
        &[],
        &["xmm3", "xmm4", "condition_flags"],
    );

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
    push_group(
        &mut constraints,
        &[X86_64_ATOMIC_LOAD],
        &[UseGpr, EarlyDefGpr],
        &[],
        &[],
        &[],
    );
    push_flags_clobber(
        &mut constraints,
        X86_64_ATOMIC_UPDATE,
        &[UseGpr, UseGpr, EarlyDefGpr],
    );
    constraints.push(row(
        X86_64_ATOMIC_BITWISE_UPDATE,
        fixed_list(&["rdx", "rcx"], &["r8"]),
        Vec::new(),
        Vec::new(),
        units(&["rax", "condition_flags"]),
    ));
    // `lock cmpxchg16b` pins the expected 128-bit value in `rdx:rax` and the
    // desired value in `rcx:rbx`, clobbering `rax`, `rdx`, and condition flags.
    constraints.push(row(
        X86_64_ATOMIC_COMPARE_EXCHANGE_WIDE,
        vec![
            allocatable(0, Access::Use, GPR64),
            fixed(1, Access::Use, "rax"),
            fixed(2, Access::Use, "rdx"),
            fixed(3, Access::Use, "rbx"),
            fixed(4, Access::Use, "rcx"),
            super::early_clobber(allocatable(5, Access::Def, GPR64)),
            super::early_clobber(allocatable(6, Access::Def, GPR64)),
        ],
        Vec::new(),
        Vec::new(),
        units(&["rax", "rdx", "condition_flags"]),
    ));
    for (key, outputs) in [
        (X86_64_ATOMIC_COMPARE_EXCHANGE, 1),
        (X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE, 2),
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
        constraints.push(row(
            key,
            operands,
            Vec::new(),
            Vec::new(),
            units(&["rax", "condition_flags"]),
        ));
    }
    push(
        &mut constraints,
        X86_64_SAVE_FLOATING_CONTROL,
        Vec::new(),
        &["rsp", "mxcsr"],
        &[],
        &[],
    );
    push(
        &mut constraints,
        X86_64_RESTORE_FLOATING_CONTROL,
        Vec::new(),
        &["rsp"],
        &["mxcsr"],
        &[],
    );

    if !constraints.is_sorted_by_key(|constraint| constraint.key) {
        constraints.sort_by_key(|constraint| constraint.key);
    }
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

// Build and validate the canonical x86-64 catalog once per process so
// `prepare_x86_64_register_constraint_catalog` and `*_for` reuse it without
// re-validating hundreds of rows on every compile.
pub(crate) fn canonical_x86_64_register_constraint_catalog()
-> &'static PreparedRegisterConstraintCatalog {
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
