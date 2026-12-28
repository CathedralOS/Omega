// Maps each AArch64 target profile to its ABI variant (`Aapcs64` vs `Darwin`),
// x18 platform-register reservation rule, and `SelectedConstraintKeys` table.

use crate::register_model::*;
use ::register_model::{
    RequiredEnvironmentConstraintKeys, TargetRegisterEnvironmentConstraintKeys,
};
use selected_instructions::SelectedConstraintKeys;
use std::sync::OnceLock;
use target::{Architecture, NativeTarget, ObjectFormat};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64SelectedAbi {
    Aapcs64,
    /// AAPCS64 with x18 reserved for the platform, as on Apple (Darwin) and
    /// Windows. Calls preserve x18 and the allocator never assigns it.
    Darwin,
}

pub fn aarch64_selected_abi(target: NativeTarget) -> Option<Aarch64SelectedAbi> {
    match (target.architecture, target.object_format) {
        (Architecture::Aarch64, ObjectFormat::Elf) => Some(Aarch64SelectedAbi::Aapcs64),
        (Architecture::Aarch64, ObjectFormat::MachO | ObjectFormat::Coff) => {
            Some(Aarch64SelectedAbi::Darwin)
        }
        (Architecture::X86_64, _)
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

/// Reservation overlay that withholds x18 from the allocator. Apple uses x18
/// as the platform register and Windows keeps the Thread Environment Block
/// pointer there. The name stays Darwin's, like the `darwin-aapcs64`
/// convention, because the overlay name is part of the reservation identity.
pub const AARCH64_PLATFORM_RESERVATION_OVERLAY: &str = "darwin.aarch64.platform";

/// Every target on the x18-reserving ABI activates the platform overlay, so
/// the reservation and the call convention that preserves x18 cannot disagree.
pub fn aarch64_reserves_platform_register(target: NativeTarget) -> bool {
    aarch64_selected_abi(target) == Some(Aarch64SelectedAbi::Darwin)
}

// Cache the three canonical AArch64 targets in `OnceLock`s so repeated
// compilation queries clone a prebuilt key table instead of reassembling it.
pub fn aarch64_selected_constraint_keys(target: NativeTarget) -> Option<SelectedConstraintKeys> {
    let slot = if target == NativeTarget::linux_arm64() {
        Some(0)
    } else if target == NativeTarget::macos_arm64() {
        Some(1)
    } else if target == NativeTarget::windows_arm64() {
        Some(2)
    } else {
        None
    };
    if let Some(slot) = slot {
        static CACHE: [OnceLock<SelectedConstraintKeys>; 3] = [const { OnceLock::new() }; 3];
        return Some(
            CACHE[slot]
                .get_or_init(|| build_aarch64_selected_constraint_keys(target).unwrap())
                .clone(),
        );
    }
    build_aarch64_selected_constraint_keys(target)
}

fn build_aarch64_selected_constraint_keys(target: NativeTarget) -> Option<SelectedConstraintKeys> {
    let abi = aarch64_selected_abi(target)?;
    let darwin = abi == Aarch64SelectedAbi::Darwin;
    let (return_i64, return_unit) = match abi {
        Aarch64SelectedAbi::Aapcs64 => (AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT),
        Aarch64SelectedAbi::Darwin => (AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT),
    };
    let mut rows =
        TargetRegisterEnvironmentConstraintKeys::from_required(RequiredEnvironmentConstraintKeys {
            crash: AARCH64_CRASH,
            materialize_i64: AARCH64_MATERIALIZE_I64,
            materialize_boolean: AARCH64_MATERIALIZE_BOOLEAN,
            copy_i64: AARCH64_COPY_I64,
            extend_integer_word: AARCH64_EXTEND_INTEGER_WORD,
            add_i64: AARCH64_ADD_I64,
            subtract_i64: AARCH64_SUBTRACT_I64,
            multiply_i64: AARCH64_MULTIPLY_I64,
            saturating_subtract_unsigned: AARCH64_SATURATING_SUBTRACT_UNSIGNED,
            saturating_add_u64: AARCH64_SATURATING_ADD_U64,
            divide_u64: AARCH64_DIVIDE_U64,
            remainder_u64: AARCH64_REMAINDER_U64,
            remainder_i64: AARCH64_REMAINDER_I64,
            divide_i64: AARCH64_DIVIDE_I64,
            shift_i64: AARCH64_SHIFT_I64,
            saturating_add_clamped: AARCH64_SATURATING_ADD_CLAMPED,
            saturating_subtract_clamped: AARCH64_SATURATING_SUBTRACT_CLAMPED,
            saturating_divide_signed: AARCH64_SATURATING_DIVIDE_SIGNED,
            saturating_multiply_clamped: AARCH64_SATURATING_MULTIPLY_CLAMPED,
            saturating_multiply_u64: AARCH64_SATURATING_MULTIPLY_U64,
            trapping_binary: AARCH64_TRAPPING_BINARY,
            trapping_fixed_pair: AARCH64_TRAPPING_FIXED_PAIR,
            trapping_shift: AARCH64_TRAPPING_SHIFT,
            trapping_convert: AARCH64_TRAPPING_CONVERT,
            add_i64_immediate: AARCH64_ADD_I64_IMMEDIATE,
            subtract_i64_immediate: AARCH64_SUBTRACT_I64_IMMEDIATE,
            compare_i64_zero: AARCH64_COMPARE_I64_ZERO,
            compare_i64: AARCH64_COMPARE_I64,
            compare_i64_immediate: AARCH64_COMPARE_I64_IMMEDIATE,
            conditional_branch: AARCH64_CONDITIONAL_BRANCH,
            jump: AARCH64_JUMP,
            return_i64,
            return_unit,
        });
    apply_aarch64_optional_instruction_keys(&mut rows);
    rows.packed_clmul_xor_u64x2_reg =
        (target.object_format == ObjectFormat::MachO).then_some(AARCH64_PACKED_CLMUL_XOR_U64X2_REG);
    rows.packed_dot_add_u8x16_to_u32x4 = Some(if target == NativeTarget::macos_arm64() {
        AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4
    } else {
        AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_NEON
    });
    rows.packed_dot_add_u8x16_to_u32x4_reg = Some(if target == NativeTarget::macos_arm64() {
        AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG
    } else {
        AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON
    });
    rows.hosted_exit_process_i32 = if target == NativeTarget::linux_arm64() {
        Some(AARCH64_HOSTED_EXIT_PROCESS_I32)
    } else if target == NativeTarget::macos_arm64() {
        Some(AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32)
    } else {
        None
    };
    rows.hosted_write_byte_i32 = if target == NativeTarget::linux_arm64() {
        Some(AARCH64_HOSTED_WRITE_BYTE_I32)
    } else if target == NativeTarget::macos_arm64() {
        Some(AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32)
    } else {
        None
    };
    rows.call_unit_mixed = (match abi {
        Aarch64SelectedAbi::Aapcs64 => aarch64_aapcs64_mixed_unit_call_keys(),
        Aarch64SelectedAbi::Darwin => aarch64_darwin_mixed_unit_call_keys(),
    })
    .into_iter()
    .chain(aarch64_vector128_unit_call_keys(darwin))
    .collect();
    rows.call_unit = match abi {
        Aarch64SelectedAbi::Aapcs64 => aarch64_aapcs64_register_unit_call_keys(),
        Aarch64SelectedAbi::Darwin => aarch64_darwin_register_unit_call_keys(),
    };
    rows.call_scalar = (match abi {
        Aarch64SelectedAbi::Aapcs64 => aarch64_aapcs64_register_call_keys(),
        Aarch64SelectedAbi::Darwin => aarch64_darwin_register_call_keys(),
    })
    .into_iter()
    .chain(aarch64_float_scalar_call_keys(darwin))
    .chain(aarch64_vector128_scalar_call_keys(darwin))
    .collect();
    rows.call_normalized_foreign = (match abi {
        Aarch64SelectedAbi::Aapcs64 => aarch64_aapcs64_normalized_foreign_call_keys(),
        Aarch64SelectedAbi::Darwin => aarch64_darwin_normalized_foreign_call_keys(),
    })
    .into_iter()
    .chain(
        (target.object_format == ObjectFormat::Elf)
            .then(aarch64_linux_system_call_keys)
            .into_iter()
            .flatten(),
    )
    .collect();
    rows.call_aggregate = aarch64_register_aggregate_call_keys(darwin)
        .into_iter()
        .chain(aarch64_mixed_aggregate_call_keys(darwin))
        .chain(aarch64_indirect_aggregate_call_keys(darwin))
        .chain(aarch64_vector128_aggregate_call_keys(darwin))
        .collect();
    rows.return_aggregate = aarch64_register_aggregate_return_keys(darwin)
        .into_iter()
        .chain(std::iter::once(aarch64_vector128_return_key(darwin)))
        .collect();
    rows.return_float = aarch64_float_scalar_return_keys(darwin);
    let mut completed = SelectedConstraintKeys {
        rows,
        invoke_no_normal: Vec::new(),
    };
    completed.invoke_no_normal = completed.ordinary_call_constraints();
    Some(completed)
}
