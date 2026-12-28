// Maps an x86-64 `NativeTarget` to its ABI and caches the full
// `SelectedConstraintKeys` table used by instruction selection.

use crate::register_model::*;
use register_model::{RequiredEnvironmentConstraintKeys, TargetRegisterEnvironmentConstraintKeys};
use selected_instructions::SelectedConstraintKeys;
use target::{Architecture, NativeTarget, ObjectFormat};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64SelectedAbi {
    SystemV,
    Microsoft,
}

pub fn x86_64_selected_abi(target: NativeTarget) -> Option<X86_64SelectedAbi> {
    match (target.architecture, target.object_format) {
        (Architecture::X86_64, ObjectFormat::Elf | ObjectFormat::MachO) => {
            Some(X86_64SelectedAbi::SystemV)
        }
        (Architecture::X86_64, ObjectFormat::Coff) => Some(X86_64SelectedAbi::Microsoft),
        (Architecture::Aarch64, _)
        | (_, ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape)
        | (
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64,
            _,
        ) => None,
    }
}

/// A call must search just one ABI bank, even when two rows have the same
/// fixed operands (e.g. no arguments) but different clobbers.
pub fn x86_64_call_bank(abi: X86_64SelectedAbi) -> &'static SelectedConstraintKeys {
    static BANKS: [std::sync::OnceLock<SelectedConstraintKeys>; 2] =
        [const { std::sync::OnceLock::new() }; 2];
    BANKS[usize::from(abi == X86_64SelectedAbi::Microsoft)]
        .get_or_init(|| build_x86_64_selected_constraint_keys(abi, false, false))
}

pub fn x86_64_selected_constraint_keys(target: NativeTarget) -> Option<SelectedConstraintKeys> {
    let abi = x86_64_selected_abi(target)?;
    let is_elf = target.object_format == ObjectFormat::Elf;
    let is_hosted = crate::hosted_syscall_target(target);
    // Cache all 8 combinations of `(microsoft_abi, is_elf, is_hosted)` once per
    // process so instruction selection avoids rebuilding this table per compile.
    let slot = (usize::from(abi == X86_64SelectedAbi::Microsoft) << 2)
        | (usize::from(is_elf) << 1)
        | usize::from(is_hosted);
    static CACHE: [std::sync::OnceLock<SelectedConstraintKeys>; 8] =
        [const { std::sync::OnceLock::new() }; 8];
    Some(
        CACHE[slot]
            .get_or_init(|| {
                let mut keys = build_x86_64_selected_constraint_keys(abi, is_elf, is_hosted);
                if abi == X86_64SelectedAbi::Microsoft {
                    // The effect catalog must cover both sets of ordinary calls.
                    // Foreign calls and process entry only use the native bank.
                    let private = x86_64_call_bank(X86_64SelectedAbi::SystemV);
                    keys.call_unit.extend_from_slice(&private.call_unit);
                    keys.call_unit_mixed
                        .extend_from_slice(&private.call_unit_mixed);
                    keys.call_scalar.extend_from_slice(&private.call_scalar);
                    keys.call_aggregate
                        .extend_from_slice(&private.call_aggregate);
                    keys.return_aggregate
                        .extend_from_slice(&private.return_aggregate);
                    keys.invoke_no_normal = keys.ordinary_call_constraints();
                }
                keys
            })
            .clone(),
    )
}

fn build_x86_64_selected_constraint_keys(
    abi: X86_64SelectedAbi,
    is_elf: bool,
    is_hosted: bool,
) -> SelectedConstraintKeys {
    let microsoft = abi == X86_64SelectedAbi::Microsoft;
    let (return_i64, return_unit) = match abi {
        X86_64SelectedAbi::SystemV => (X86_64_SYSTEM_V_RETURN, X86_64_SYSTEM_V_RETURN_UNIT),
        X86_64SelectedAbi::Microsoft => (X86_64_MICROSOFT_RETURN, X86_64_MICROSOFT_RETURN_UNIT),
    };
    let mut rows =
        TargetRegisterEnvironmentConstraintKeys::from_required(RequiredEnvironmentConstraintKeys {
            crash: X86_64_CRASH,
            materialize_i64: X86_64_MATERIALIZE_I64,
            materialize_boolean: X86_64_MATERIALIZE_BOOLEAN,
            copy_i64: X86_64_COPY_I64,
            extend_integer_word: X86_64_EXTEND_INTEGER_WORD,
            add_i64: X86_64_ADD_I64,
            subtract_i64: X86_64_SUBTRACT_I64,
            multiply_i64: X86_64_MULTIPLY_I64,
            saturating_subtract_unsigned: X86_64_SATURATING_SUBTRACT_UNSIGNED,
            saturating_add_u64: X86_64_SATURATING_ADD_U64,
            divide_u64: X86_64_DIVIDE_U64,
            remainder_u64: X86_64_REMAINDER_U64,
            remainder_i64: X86_64_REMAINDER_I64,
            divide_i64: X86_64_DIVIDE_I64,
            shift_i64: X86_64_SHIFT_I64,
            saturating_add_clamped: X86_64_SATURATING_ADD_CLAMPED,
            saturating_subtract_clamped: X86_64_SATURATING_SUBTRACT_CLAMPED,
            saturating_divide_signed: X86_64_SATURATING_DIVIDE_SIGNED,
            saturating_multiply_clamped: X86_64_SATURATING_MULTIPLY_CLAMPED,
            saturating_multiply_u64: X86_64_SATURATING_MULTIPLY_U64,
            trapping_binary: X86_64_TRAPPING_BINARY,
            trapping_fixed_pair: X86_64_TRAPPING_FIXED_PAIR,
            trapping_shift: X86_64_TRAPPING_SHIFT,
            trapping_convert: X86_64_TRAPPING_CONVERT,
            add_i64_immediate: X86_64_ADD_I64_IMMEDIATE,
            subtract_i64_immediate: X86_64_SUBTRACT_I64_IMMEDIATE,
            compare_i64_zero: X86_64_COMPARE_I64_ZERO,
            compare_i64: X86_64_COMPARE_I64,
            compare_i64_immediate: X86_64_COMPARE_I64_IMMEDIATE,
            conditional_branch: X86_64_CONDITIONAL_BRANCH,
            jump: X86_64_JUMP,
            return_i64,
            return_unit,
        });
    apply_x86_64_optional_instruction_keys(&mut rows);
    rows.load_packed = Some(X86_64_LOAD_PACKED);
    rows.store_packed = Some(X86_64_STORE_PACKED);
    rows.hosted_exit_process_i32 = is_hosted.then_some(X86_64_HOSTED_EXIT_PROCESS_I32);
    rows.hosted_write_byte_i32 = is_hosted.then_some(X86_64_HOSTED_WRITE_BYTE_I32);
    rows.call_aggregate = match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_aggregate_call_keys()
            .into_iter()
            .chain(x86_64_system_v_mixed_aggregate_call_keys())
            .chain(x86_64_indirect_aggregate_call_keys(false))
            .chain(x86_64_system_v_vector128_aggregate_call_keys())
            .collect(),
        X86_64SelectedAbi::Microsoft => x86_64_microsoft_aggregate_call_keys()
            .into_iter()
            .chain(x86_64_microsoft_mixed_aggregate_call_keys())
            .chain(x86_64_indirect_aggregate_call_keys(true))
            .collect(),
    };
    rows.return_aggregate = match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_aggregate_return_keys()
            .into_iter()
            .chain(std::iter::once(x86_64_system_v_vector128_return_key()))
            .collect(),
        X86_64SelectedAbi::Microsoft => x86_64_microsoft_aggregate_return_keys(),
    };
    rows.call_unit_mixed = match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_mixed_unit_call_keys(),
        X86_64SelectedAbi::Microsoft => x86_64_microsoft_mixed_unit_call_keys(),
    };
    rows.call_unit = match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_register_unit_call_keys(),
        X86_64SelectedAbi::Microsoft => x86_64_microsoft_register_unit_call_keys(),
    };
    rows.call_scalar = (match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_register_call_keys(),
        X86_64SelectedAbi::Microsoft => x86_64_microsoft_register_call_keys(),
    })
    .into_iter()
    .chain(x86_64_float_scalar_call_keys(microsoft))
    .collect();
    rows.call_normalized_foreign = (match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_normalized_foreign_call_keys(),
        X86_64SelectedAbi::Microsoft => x86_64_microsoft_normalized_foreign_call_keys(),
    })
    .into_iter()
    .chain(
        is_elf
            .then(x86_64_linux_system_call_keys)
            .into_iter()
            .flatten(),
    )
    .collect();
    rows.return_float = x86_64_float_scalar_return_keys(microsoft);
    let mut completed = SelectedConstraintKeys {
        rows,
        invoke_no_normal: Vec::new(),
    };
    completed.invoke_no_normal = completed.ordinary_call_constraints();
    completed
}
