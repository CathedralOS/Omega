// We measure the real machine-code encoding length (in bytes) of a single
// `ENode`, `SelectedInstruction`, or instruction sequence for x86-64 and
// AArch64. `Encoding` assigns each distinct virtual register a fresh low
// physical register from its bank (`rax`/`rcx`/`rdx`/`rbx`, `xmm0`..`xmm3` or `ymm0`..`ymm3`
// on x86-64; `x0`..`x3` or `q0`..`q3` on AArch64) while preserving repeated
// source operands so alias-sensitive encodings pick the right form, looks up
// the unique baseline alternative in the ISA machine-effect catalog
// (`baseline_key`), and invokes the real ISA encoder to get the exact byte count.

// These counts reflect a fixed low-register binding before register allocation:
// we deliberately do not model post-allocation coalescing, REX-requiring high
// registers, spills, or opt-in `OptimizationSelected` alternatives (such as
// x86 `xor`-zeroing, which clobbers RFLAGS). Any unsupported architecture,
// barrier/memory form, tied operand, or ambiguous alternative returns `None`
// rather than guessing a byte length.

// Exhaustive roster and shifted-register encoder audits live in the test-only
// `catalog` submodule (`catalog.rs` and `catalog/shifted.rs`).

use super::*;
use register_environment::baseline_target_register_environment;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instruction_analyses::machine_effects::{
    machine_semantic_kind, prepared_machine_effect_catalog,
};
use selected_instructions::{
    MachineAlternativeApplicability, MachineAlternativeKey, MachineBarrier,
    MachineEffectDeclaration, MachineMemoryEffect,
};
use target::NativeTarget;

// A row's price depends on its complete instruction kind (including immediates),
// constraint and low-register binding. The binding uses the operand class and
// the first position of the same virtual register. Validate every row before
// sharing a price, even if its kind and operand count have already occurred.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Encoding {
    architecture: Architecture,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    bindings: [Option<(RegisterClassId, u8)>; 4],
}

impl Encoding {
    fn of(architecture: Architecture, instruction: &SelectedInstruction) -> Option<Self> {
        let operands = &instruction.operands;
        if operands.len() > 4 {
            return None;
        }
        let (result, inputs) = operands.split_last()?;
        if result.access != RegisterOperandAccess::Def
            || inputs.iter().any(|input| {
                input.access != RegisterOperandAccess::Use
                    || input.virtual_register == result.virtual_register
            })
            || operands.iter().enumerate().any(|(index, operand)| {
                usize::from(operand.operand) != index
                    || operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
            })
        {
            return None;
        }
        let mut bindings = [None; 4];
        for (index, operand) in operands.iter().enumerate() {
            let slot = operands[..index]
                .iter()
                .position(|earlier| earlier.virtual_register == operand.virtual_register)
                .unwrap_or(index);
            bindings[index] = Some((operand.class, slot as u8));
        }
        Some(Self {
            architecture,
            kind: instruction.kind,
            constraint: instruction.constraint,
            bindings,
        })
    }
}

struct BaselineByteCostContext {
    environment: register_environment::ValidatedTargetRegisterEnvironment,
    effects: std::sync::Arc<selected_instructions::PreparedMachineEffectCatalog>,
    gpr_views: [Option<RegisterViewId>; 4],
    vec_views: [Option<RegisterViewId>; 4],
    wide_views: [Option<RegisterViewId>; 4],
    zmm_views: [Option<RegisterViewId>; 4],
    float_views: [Option<RegisterViewId>; 4],
}

fn baseline_byte_cost_context(arch: Architecture) -> Option<&'static BaselineByteCostContext> {
    let build = |target: NativeTarget, gpr_names: [&str; 4], vec_names: [&str; 4]| {
        let environment = baseline_target_register_environment(target).ok()?;
        let model = environment.physical().model();
        let effects = prepared_machine_effect_catalog(target, environment.constraints()).ok()?;
        let gpr_views = gpr_names.map(|name| model.view_named(name).map(|view| view.id));
        let vec_views = vec_names.map(|name| model.view_named(name).map(|view| view.id));
        let wide_views =
            ["ymm0", "ymm1", "ymm2", "ymm3"].map(|name| model.view_named(name).map(|view| view.id));
        let zmm_views =
            ["zmm0", "zmm1", "zmm2", "zmm3"].map(|name| model.view_named(name).map(|view| view.id));
        let float_views =
            ["d0", "d1", "d2", "d3"].map(|name| model.view_named(name).map(|view| view.id));
        Some(BaselineByteCostContext {
            zmm_views,
            float_views,
            environment,
            effects,
            gpr_views,
            vec_views,
            wide_views,
        })
    };
    match arch {
        Architecture::X86_64 => {
            static X64: std::sync::OnceLock<Option<BaselineByteCostContext>> =
                std::sync::OnceLock::new();
            X64.get_or_init(|| {
                build(
                    NativeTarget::linux_x64(),
                    ["rax", "rcx", "rdx", "rbx"],
                    ["xmm0", "xmm1", "xmm2", "xmm3"],
                )
            })
            .as_ref()
        }
        Architecture::Aarch64 => {
            static ARM64: std::sync::OnceLock<Option<BaselineByteCostContext>> =
                std::sync::OnceLock::new();
            ARM64
                .get_or_init(|| {
                    build(
                        NativeTarget::linux_arm64(),
                        ["x0", "x1", "x2", "x3"],
                        ["q0", "q1", "q2", "q3"],
                    )
                })
                .as_ref()
        }
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

impl Encoding {
    fn bytes(&self) -> Option<u32> {
        // Pure DAG rows have no ABI operands. Use the same baseline environment
        // on every host, including when comparing two targets in one process.
        let context = baseline_byte_cost_context(self.architecture)?;
        let physical = context.environment.physical();
        let mut views = [RegisterViewId(0); 4];
        let mut count = 0;
        for (index, (class, position)) in self.bindings.into_iter().flatten().enumerate() {
            let slot = usize::from(position);
            let class = physical.model().class(class)?;
            let view = [
                context.gpr_views[slot],
                context.vec_views[slot],
                context.wide_views[slot],
                context.zmm_views[slot],
                context.float_views[slot],
            ]
            .into_iter()
            .flatten()
            .find(|view| class.views.contains(view))?;
            views[index] = view;
            count = index + 1;
        }

        // Read the baseline alternative from the ISA catalog. In particular,
        // x86 subtraction and multiplication have distinct alias partitions.
        // An optimization-selected alternative needs separate evidence.
        let declaration = context
            .effects
            .catalog()
            .declaration_by_semantic(machine_semantic_kind(self.kind))?;
        if declaration.constraint != self.constraint
            || declaration.barrier != MachineBarrier::None
            || declaration.memory != MachineMemoryEffect::NoneV1
        {
            return None;
        }
        let views = &views[..count];
        let key = baseline_key(declaration, physical, views)?;
        let length = match self.architecture {
            Architecture::X86_64 => {
                isa_x86_64::encode_x86_64_selected_form(physical, self.kind, key, views)
                    .ok()?
                    .bytes()
                    .len()
            }
            Architecture::Aarch64 => {
                isa_aarch64::encode_aarch64_selected_form(physical, self.kind, key, views)
                    .ok()?
                    .bytes()
                    .len()
            }
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => return None,
        };
        u32::try_from(length).ok()
    }
}

/// Constraint keys and register classes extracted from `EmitRows` so the fast
/// byte-length table validates exact constraint keys, arity, operand classes,
/// and immediate/shift bounds without cold-initializing `MachineEffectCatalog`.
#[derive(Clone, Copy)]
pub(super) struct FastByteCostSchema {
    pub(super) gpr_class: RegisterClassId,
    pub(super) vec_class: Option<RegisterClassId>,
    pub(super) mat_key: register_model::RegisterConstraintKey,
    pub(super) copy_key: register_model::RegisterConstraintKey,
    pub(super) add_key: register_model::RegisterConstraintKey,
    pub(super) sub_key: register_model::RegisterConstraintKey,
    pub(super) mul_key: register_model::RegisterConstraintKey,
    pub(super) ext_key: register_model::RegisterConstraintKey,
    pub(super) add_imm_key: Option<register_model::RegisterConstraintKey>,
    pub(super) sub_imm_key: Option<register_model::RegisterConstraintKey>,
    pub(super) madd_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_zero_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_copy_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_add_u32x4_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_sub_i32x4_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_add_i16x8_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_sub_i16x8_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_and_u32x4_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_or_u32x4_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_xor_u32x4_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_xor_u64x2_key: Option<register_model::RegisterConstraintKey>,
    pub(super) vec_and_i16x8_key: Option<register_model::RegisterConstraintKey>,
}

impl FastByteCostSchema {
    pub(super) fn from_emit_rows(rows: &EmitRows<'_>) -> Self {
        Self {
            gpr_class: rows.mat_row.operands[0].class,
            vec_class: rows.vec128_class,
            mat_key: rows.mat_key,
            copy_key: rows.copy_key,
            add_key: rows.add_key,
            sub_key: rows.sub_key,
            mul_key: rows.mul_key,
            ext_key: rows.ext_key,
            add_imm_key: rows.add_imm_key.map(|(key, _)| key),
            sub_imm_key: rows.sub_imm_key.map(|(key, _)| key),
            madd_key: rows.madd_key.map(|(key, _)| key),
            vec_zero_key: rows.vec.zero.map(|(key, _)| key),
            vec_copy_key: rows.vec.copy_128.map(|(key, _)| key),
            vec_add_u32x4_key: rows.vec.add_u32x4.map(|(key, _)| key),
            vec_sub_i32x4_key: rows.vec.sub_i32x4.map(|(key, _)| key),
            vec_add_i16x8_key: rows.vec.add_i16x8.map(|(key, _)| key),
            vec_sub_i16x8_key: rows.vec.sub_i16x8.map(|(key, _)| key),
            vec_and_u32x4_key: rows.vec.and_u32x4.map(|(key, _)| key),
            vec_or_u32x4_key: rows.vec.or_u32x4.map(|(key, _)| key),
            vec_xor_u32x4_key: rows.vec.xor_u32x4.map(|(key, _)| key),
            vec_xor_u64x2_key: rows.vec.xor_u64x2.map(|(key, _)| key),
            vec_and_i16x8_key: rows.vec.and_i16x8.map(|(key, _)| key),
        }
    }
}

fn has_exact_class_arity(
    bindings: [Option<(RegisterClassId, u8)>; 4],
    arity: usize,
    expected_class: RegisterClassId,
) -> bool {
    bindings[..arity]
        .iter()
        .all(|entry| matches!(entry, Some((class, _)) if *class == expected_class))
        && bindings[arity..].iter().all(Option::is_none)
}

fn x86_bitwise_imm_bytes(
    bindings: [Option<(RegisterClassId, u8)>; 4],
    extension: u8,
    immediate: i32,
) -> Option<u32> {
    let (_, src_slot) = bindings[0]?;
    let (_, dst_slot) = bindings[1]?;
    let wide = extension != 4 || immediate < 0;
    let copy_len = if src_slot == dst_slot {
        0u32
    } else if wide {
        3
    } else {
        2
    };
    let prefix = u32::from(wide);
    let op_len = if i8::try_from(immediate).is_ok() {
        prefix + 3
    } else if dst_slot == 0 {
        prefix + 5
    } else {
        prefix + 6
    };
    Some(copy_len + op_len)
}

/// Closed-form exact encoded byte lengths for common pure forms at the fixed
/// low-register binding (`rax`/`rcx`/`rdx`/`rbx` or `x0`..`x3`, `q0`..`q3`).
/// Returns `None` for any form, constraint, operand class, or bound not
/// guaranteed to match `Encoding::bytes()`.
fn fast_pure_encoded_bytes(encoding: &Encoding, schema: FastByteCostSchema) -> Option<u32> {
    let gpr = schema.gpr_class;
    let check_gpr = |key, arity| {
        encoding.constraint == key && has_exact_class_arity(encoding.bindings, arity, gpr)
    };
    let check_vec = |key: Option<register_model::RegisterConstraintKey>, arity| {
        let Some(vec) = schema.vec_class else {
            return false;
        };
        key == Some(encoding.constraint) && has_exact_class_arity(encoding.bindings, arity, vec)
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "closed fast path falling back to the real encoder for all remaining forms"
    )]
    match encoding.architecture {
        Architecture::Aarch64 => match encoding.kind {
            SelectedInstructionKind::MaterializeI64 { value } if check_gpr(schema.mat_key, 1) => {
                let raw = match value.into_integer_value() {
                    semantic_vocabulary::IntegerValue::Unsigned(v) => u64::try_from(v).ok()?,
                    semantic_vocabulary::IntegerValue::Signed(v) => i64::try_from(v).ok()? as u64,
                };
                if raw == 0 {
                    return Some(4);
                }
                let non_zero_halfwords = (0..4)
                    .filter(|shift| ((raw >> (shift * 16)) & 0xffff) != 0)
                    .count();
                let non_ffff_halfwords = (0..4)
                    .filter(|shift| ((raw >> (shift * 16)) & 0xffff) != 0xffff)
                    .count();
                let words = non_zero_halfwords.min(non_ffff_halfwords).max(1);
                // Logical bitmask immediates encode in 4 bytes; let the real encoder handle them
                // if `words > 1` so we never over-estimate.
                (words == 1).then_some(4)
            }
            SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
            | SelectedInstructionKind::BitwiseNotI64
                if check_gpr(schema.copy_key, 2) =>
            {
                Some(4)
            }
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
                if check_gpr(schema.add_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::AddShiftedLeftI64 { shift }
                if (1..=63).contains(&shift) && check_gpr(schema.add_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::ShiftedAluI64 { shift, .. }
                if shift < 64 && check_gpr(schema.add_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::MultiplyAddI64
                if schema.madd_key.is_some_and(|key| check_gpr(key, 4)) =>
            {
                Some(4)
            }
            SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
                if check_gpr(schema.sub_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
                if check_gpr(schema.mul_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                if schema.add_imm_key.is_some_and(|key| check_gpr(key, 2)) =>
            {
                let semantic_vocabulary::IntegerValue::Unsigned(raw_value) =
                    immediate.into_integer_value()
                else {
                    return None;
                };
                if raw_value <= 0xfff || (raw_value <= 0xfff_000 && (raw_value & 0xfff) == 0) {
                    Some(4)
                } else {
                    None
                }
            }
            SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
                if schema.sub_imm_key.is_some_and(|key| check_gpr(key, 2)) =>
            {
                let semantic_vocabulary::IntegerValue::Unsigned(raw_value) =
                    immediate.into_integer_value()
                else {
                    return None;
                };
                if raw_value <= 0xfff || (raw_value <= 0xfff_000 && (raw_value & 0xfff) == 0) {
                    Some(4)
                } else {
                    None
                }
            }
            SelectedInstructionKind::WrappingAddI64Immediate { offset }
                if schema.add_imm_key.is_some_and(|key| check_gpr(key, 2)) =>
            {
                let raw_value = u128::from(offset.unsigned_abs());
                if raw_value <= 0xfff || (raw_value <= 0xfff_000 && (raw_value & 0xfff) == 0) {
                    Some(4)
                } else {
                    None
                }
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift }
            | SelectedInstructionKind::ShiftRightU64Immediate { shift }
            | SelectedInstructionKind::ShiftRightI64Immediate { shift }
            | SelectedInstructionKind::RotateRightI64Immediate { shift }
                if (1..=63).contains(&shift) && check_gpr(schema.ext_key, 2) =>
            {
                Some(4)
            }
            SelectedInstructionKind::RotateRightI32Immediate { shift }
                if (1..=31).contains(&shift) && check_gpr(schema.ext_key, 2) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedMaterializeZero if check_vec(schema.vec_zero_key, 1) => {
                Some(4)
            }
            SelectedInstructionKind::PackedCopy128Reg if check_vec(schema.vec_copy_key, 2) => {
                Some(4)
            }
            SelectedInstructionKind::PackedAddU32x4Reg
                if check_vec(schema.vec_add_u32x4_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedSubI32x4Reg
                if check_vec(schema.vec_sub_i32x4_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedAddI16x8Reg
                if check_vec(schema.vec_add_i16x8_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedSubI16x8Reg
                if check_vec(schema.vec_sub_i16x8_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedBitAndU32x4Reg
                if check_vec(schema.vec_and_u32x4_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedBitOrU32x4Reg
                if check_vec(schema.vec_or_u32x4_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedBitXorU32x4Reg
                if check_vec(schema.vec_xor_u32x4_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedBitXorU64x2Reg
                if check_vec(schema.vec_xor_u64x2_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::PackedBitAndI16x8Reg
                if check_vec(schema.vec_and_i16x8_key, 3) =>
            {
                Some(4)
            }
            _ => None,
        },
        Architecture::X86_64 => match encoding.kind {
            SelectedInstructionKind::MaterializeI64 { value } if check_gpr(schema.mat_key, 1) => {
                let bits = match value.into_integer_value() {
                    semantic_vocabulary::IntegerValue::Unsigned(v) => u64::try_from(v).ok()?,
                    semantic_vocabulary::IntegerValue::Signed(v) => i64::try_from(v).ok()? as u64,
                };
                if bits <= u64::from(u32::MAX) {
                    Some(5) // mov r32, imm32
                } else if (bits as i32 as i64 as u64) == bits {
                    Some(7) // mov r64, imm32 sign-extended
                } else {
                    Some(10) // movabs r64, imm64
                }
            }
            SelectedInstructionKind::CopyI64 if check_gpr(schema.copy_key, 2) => Some(3),
            SelectedInstructionKind::ZeroExtendU8 | SelectedInstructionKind::ZeroExtendU16
                if check_gpr(schema.copy_key, 2) =>
            {
                Some(3)
            }
            SelectedInstructionKind::ZeroExtendU32 if check_gpr(schema.copy_key, 2) => Some(2),
            SelectedInstructionKind::SignExtendI32 if check_gpr(schema.copy_key, 2) => Some(3),
            SelectedInstructionKind::SignExtendI8 | SelectedInstructionKind::SignExtendI16
                if check_gpr(schema.copy_key, 2) =>
            {
                Some(4)
            }
            SelectedInstructionKind::BitwiseNotI64 if check_gpr(schema.copy_key, 2) => Some(6),
            SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64 { .. }
                if check_gpr(schema.add_key, 3) =>
            {
                Some(4)
            }
            SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
                if check_gpr(schema.sub_key, 3) =>
            {
                // `Encoding::of` enforces `result != inputs`, so low-reg bindings emit `mov` + op.
                Some(6)
            }
            SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
                if check_gpr(schema.mul_key, 3) =>
            {
                Some(7)
            }
            SelectedInstructionKind::WrappingAddI64Immediate { offset }
                if schema.add_imm_key.is_some_and(|key| check_gpr(key, 2)) =>
            {
                Some(if i8::try_from(offset).is_ok() { 4 } else { 7 })
            }
            SelectedInstructionKind::ExactAddI64Immediate { immediate, .. }
                if schema.add_imm_key.is_some_and(|key| check_gpr(key, 2)) =>
            {
                let semantic_vocabulary::IntegerValue::Unsigned(raw_value) =
                    immediate.into_integer_value()
                else {
                    return None;
                };
                if raw_value > i32::MAX as u128 {
                    return None;
                }
                let disp = raw_value as i32;
                Some(if i8::try_from(disp).is_ok() { 4 } else { 7 })
            }
            SelectedInstructionKind::WrappingSubtractI64Immediate { immediate }
            | SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
                if schema.sub_imm_key.is_some_and(|key| check_gpr(key, 2)) =>
            {
                let semantic_vocabulary::IntegerValue::Unsigned(raw_value) =
                    immediate.into_integer_value()
                else {
                    return None;
                };
                if raw_value > i32::MAX as u128 {
                    return None;
                }
                let disp = -(raw_value as i32);
                Some(if i8::try_from(disp).is_ok() { 4 } else { 7 })
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                if check_gpr(schema.ext_key, 2) =>
            {
                match shift {
                    1 => Some(4),
                    2 | 3 => Some(8),
                    4..=63 => Some(7),
                    0 | 64..=u8::MAX => None,
                }
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
            | SelectedInstructionKind::ShiftRightI64Immediate { shift }
            | SelectedInstructionKind::RotateRightI64Immediate { shift }
                if (1..=63).contains(&shift) && check_gpr(schema.ext_key, 2) =>
            {
                Some(if shift == 1 { 6 } else { 7 })
            }
            SelectedInstructionKind::RotateRightI32Immediate { shift }
                if (1..=31).contains(&shift) && check_gpr(schema.ext_key, 2) =>
            {
                Some(if shift == 1 { 4 } else { 5 })
            }
            SelectedInstructionKind::BitwiseAndI64Mask { width }
                if (1..=31).contains(&width) && check_gpr(schema.ext_key, 2) =>
            {
                let mask = ((1u32 << width) - 1) as i32;
                x86_bitwise_imm_bytes(encoding.bindings, 4, mask)
            }
            SelectedInstructionKind::BitwiseAndI64Immediate { mask }
            | SelectedInstructionKind::BitwiseOrI64Immediate { mask }
            | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                if check_gpr(schema.ext_key, 2) =>
            {
                let immediate = i32::try_from(mask as i64).ok()?;
                let extension = match encoding.kind {
                    SelectedInstructionKind::BitwiseAndI64Immediate { .. } => 4,
                    SelectedInstructionKind::BitwiseOrI64Immediate { .. } => 1,
                    SelectedInstructionKind::BitwiseXorI64Immediate { .. } => 6,
                    _ => unreachable!(),
                };
                x86_bitwise_imm_bytes(encoding.bindings, extension, immediate)
            }
            _ => None,
        },
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

// The tree, placement repairs and final comparison often price the same
// forms. Keep a small rotating window on the stack for this region only.
// Eviction changes only how often we call the encoder.
#[derive(Default)]
pub(super) struct RegionPrices {
    entries: [Option<(Encoding, u32)>; 8],
    next: usize,
    schema: Option<FastByteCostSchema>,
}

impl RegionPrices {
    pub(super) fn with_schema(schema: FastByteCostSchema) -> Self {
        Self {
            entries: [None; 8],
            next: 0,
            schema: Some(schema),
        }
    }

    fn price(
        &mut self,
        architecture: Architecture,
        instruction: &SelectedInstruction,
    ) -> Option<u32> {
        let encoding = Encoding::of(architecture, instruction)?;
        for (previous, bytes) in self.entries.iter().flatten() {
            if *previous == encoding {
                return Some(*bytes);
            }
        }
        let bytes = self
            .schema
            .and_then(|schema| fast_pure_encoded_bytes(&encoding, schema))
            .or_else(|| encoding.bytes())?;
        self.entries[self.next] = Some((encoding, bytes));
        self.next = (self.next + 1) % self.entries.len();
        Some(bytes)
    }

    /// A synthetic definition must be distinct from every source. Canonical
    /// child identities preserve repeated operands when selecting an alias form.
    pub(super) fn node_bytes(
        &mut self,
        graph: &AeGraph,
        rows: &EmitRows<'_>,
        node: ENode,
    ) -> Option<u32> {
        if matches!(
            node,
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..)
        ) {
            return Some(0);
        }
        let row = rows.build_form(
            &graph.forms,
            node,
            VirtualRegisterId(u32::MAX),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(graph.find_const(child).0)),
        )?;
        self.price(rows.arch, &row)
    }

    pub(super) fn sequence_bytes(
        &mut self,
        architecture: Architecture,
        rows: &[SelectedInstruction],
    ) -> Option<u64> {
        rows.iter().try_fold(0u64, |total, row| {
            total.checked_add(u64::from(self.price(architecture, row)?))
        })
    }
}

#[cfg(any(test, feature = "dag-bytes"))]
pub(super) fn node_bytes(graph: &AeGraph, rows: &EmitRows<'_>, node: ENode) -> Option<u32> {
    RegionPrices::with_schema(FastByteCostSchema::from_emit_rows(rows))
        .node_bytes(graph, rows, node)
}

#[cfg(any(test, feature = "dag-bytes"))]
pub(super) fn sequence_bytes(
    architecture: Architecture,
    rows: &[SelectedInstruction],
) -> Option<u64> {
    RegionPrices::default().sequence_bytes(architecture, rows)
}

#[cfg(any(test, feature = "dag-bytes"))]
pub(super) fn encoded_bytes(
    architecture: Architecture,
    instruction: &SelectedInstruction,
) -> Option<u32> {
    Encoding::of(architecture, instruction)?.bytes()
}

/// The pre-allocation model has no proof of dead flags or opt-in rules.
/// Resolve baseline alternatives from the actual register footprints. An
/// invalid predicate, ambiguity or missing alternative makes the row unpriced.
fn baseline_key(
    declaration: &MachineEffectDeclaration,
    physical: &ValidatedPhysicalRegisterModel,
    views: &[RegisterViewId],
) -> Option<MachineAlternativeKey> {
    use MachineAlternativeApplicability as Applies;
    let view = |index: u16| views.get(usize::from(index)).copied();
    let aliases = |left, right| Some(physical.model().aliases(view(left)?, view(right)?));
    let mut chosen = None;
    for alternative in declaration.alternatives.iter() {
        let applicable = match alternative.applicability {
            Applies::Always => true,
            Applies::ResultAliasesOperand { result, operand } => aliases(result, operand)?,
            Applies::ResultAliasesOperandAndDistinctFromOperand {
                result,
                aliased_operand,
                distinct_operand,
            } => {
                (
                    aliases(result, aliased_operand)?,
                    aliases(result, distinct_operand)?,
                ) == (true, false)
            }
            Applies::ResultAliasesOperands {
                result,
                left,
                right,
            } => (aliases(result, left)?, aliases(result, right)?) == (true, true),
            Applies::ResultDistinctFromOperands {
                result,
                left,
                right,
            } => (aliases(result, left)?, aliases(result, right)?) == (false, false),
            Applies::AtLeastOneOperandDoesNotAliasView {
                left,
                right,
                excluded_view,
            } => {
                physical.model().view(excluded_view)?;
                let operands = [view(left)?, view(right)?];
                operands
                    .into_iter()
                    .any(|operand| !physical.model().aliases(operand, excluded_view))
            }
            Applies::OptimizationSelected { .. } => false,
        };
        if applicable && chosen.replace(alternative.key).is_some() {
            return None;
        }
    }
    chosen
}

#[cfg(test)]
mod catalog;

#[cfg(test)]
mod tests {

    const IMMEDIATE_NEG_1: selected_instructions::SelectedInt64Immediate =
        selected_instructions::SelectedInt64Immediate::signed(-1);
    const IMMEDIATE_0X1001: selected_instructions::SelectedInt64Immediate =
        selected_instructions::SelectedInt64Immediate::unsigned(0x1001);

    use super::*;

    pub(super) fn selected(target: NativeTarget, node: ENode) -> SelectedInstruction {
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        rows.build_instruction(
            node,
            VirtualRegisterId(3),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
            |class| Some(VirtualRegisterId(class.0)),
        )
        .unwrap()
    }

    #[test]
    fn distinct_product_uses_move_and_imul_on_x86_and_one_word_on_arm() {
        for (target, expected) in [
            (NativeTarget::linux_x64(), 7),
            (NativeTarget::macos_arm64(), 4),
        ] {
            for right in [EClassId(0), EClassId(1)] {
                let product = selected(target, ENode::Mul(EClassId(0), right));
                assert_eq!(encoded_bytes(target.architecture, &product), Some(expected));
            }
        }
        let fused = selected(
            NativeTarget::macos_arm64(),
            ENode::Madd {
                lhs: EClassId(0),
                rhs: EClassId(1),
                addend: EClassId(2),
            },
        );
        assert_eq!(encoded_bytes(Architecture::Aarch64, &fused), Some(4));
        assert_eq!(encoded_bytes(Architecture::X86_64, &fused), None);
    }

    #[test]
    fn immediate_bits_change_the_measured_length() {
        for (target, small, large) in [
            (NativeTarget::linux_x64(), 5, 10),
            (NativeTarget::linux_arm64(), 4, 12),
        ] {
            let measure =
                |value| encoded_bytes(target.architecture, &selected(target, ENode::Const(value)));
            assert_eq!(measure(0), Some(small));
            assert_eq!(measure(0x1234_0000_5678_9abc), Some(large));
        }
    }

    #[test]
    fn x86_move_price_is_the_shortest_lossless_immediate() {
        let target = NativeTarget::linux_x64();
        for bits in [
            0,
            0x7fff_ffff,
            0x8000_0000,
            0xffff_ffff,
            0x1_0000_0000,
            0xffff_ffff_7fff_ffff,
            0xffff_ffff_8000_0000,
            u64::MAX,
        ] {
            // Compare independent candidates at the fixed low-register binding.
            let low = bits & 0xffff_ffff;
            let extended = if low & 0x8000_0000 == 0 {
                low
            } else {
                low | 0xffff_ffff_0000_0000
            };
            let expected = [(low, 5), (extended, 7), (bits, 10)]
                .into_iter()
                .filter_map(|(written, price)| (written == bits).then_some(price))
                .min();
            let row = selected(target, ENode::Const(bits));
            assert_eq!(
                encoded_bytes(target.architecture, &row),
                expected,
                "{bits:#x}"
            );
        }
    }

    #[test]
    fn output_copy_prices_match_replay() {
        for (target, expected) in [
            (NativeTarget::linux_x64(), 3),
            (NativeTarget::linux_arm64(), 4),
        ] {
            let environment = baseline_target_register_environment(target).unwrap();
            let rows = EmitRows::resolve(
                &environment,
                &environment.selected_keys(),
                target.architecture,
            )
            .unwrap();
            let copy = rows.build_copy(
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                SelectedInstructionId(0),
                SelectedInstructionProvenance::default(),
            );
            assert_eq!(encoded_bytes(target.architecture, &copy), Some(expected));
        }
    }

    #[test]
    fn unsupported_bindings_have_no_byte_count() {
        let target = NativeTarget::linux_x64();
        let mut product = selected(target, ENode::Mul(EClassId(0), EClassId(1)));
        assert_eq!(encoded_bytes(Architecture::Alpha, &product), None);
        assert_eq!(encoded_bytes(Architecture::Riscv64, &product), None);
        assert_eq!(encoded_bytes(Architecture::Wasm32, &product), None);
        product.operands[2].tied_to = Some(0);
        assert_eq!(encoded_bytes(target.architecture, &product), None);
    }

    #[test]
    fn region_prices_follow_the_encoder_across_aliases_immediates_and_eviction() {
        let mut prices = RegionPrices::default();
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let arch = target.architecture;
            let mut product = selected(target, ENode::Mul(EClassId(0), EClassId(1)));
            for source in [1, 0, 1] {
                product.operands[1].virtual_register = VirtualRegisterId(source);
                assert_eq!(prices.price(arch, &product), encoded_bytes(arch, &product));
            }
            product.operands[2].tied_to = Some(0);
            assert_eq!(prices.price(arch, &product), None);
            product.operands[2].tied_to = None;
            product.operands[2].virtual_register = VirtualRegisterId(0);
            assert_eq!(prices.price(arch, &product), None);

            for value in (0..16).map(|value| value << 32).chain([0, 1, u64::MAX]) {
                let literal = selected(target, ENode::Const(value));
                assert_eq!(prices.price(arch, &literal), encoded_bytes(arch, &literal));
            }
        }
    }

    #[test]
    fn packed_zero_uses_a_vector_register() {
        let packed = selected(NativeTarget::macos_arm64(), ENode::VecZero);
        assert_eq!(encoded_bytes(Architecture::Aarch64, &packed), Some(4));
    }

    #[test]
    fn avx2_prices_bind_low_ymm_views_and_preserve_input_widths() {
        use SelectedInstructionKind::*;
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            environment.selected_keys_ref(),
            target.architecture,
        )
        .unwrap();
        let mut graph = AeGraph::with_capacity(6);
        for (operation, expected) in [
            (PackedMaterializeZero256, 4),
            (PackedCopy256Reg, 4),
            (PackedAddI16x16Reg, 4),
            (PackedSllI32x8Reg { count: 7 }, 5),
            (PackedSplatF32x8Reg, 5),
            (PackedBroadcastGpr256 { lane_bytes: 1 }, 10),
        ] {
            let arity = rows.selected_row(operation).unwrap().1.operands.len() - 1;
            let node = graph
                .pure_node(
                    operation,
                    crate::aegraph::RegFileClass::Vec256,
                    &[EClassId(0), EClassId(1)][..arity],
                )
                .unwrap();
            let row = rows
                .build_form(
                    &graph.forms,
                    node,
                    VirtualRegisterId(3),
                    SelectedInstructionId(0),
                    SelectedInstructionProvenance::default(),
                    |class| Some(VirtualRegisterId(class.0)),
                )
                .unwrap();
            assert_eq!(
                encoded_bytes(target.architecture, &row),
                Some(expected),
                "{operation:?}"
            );
        }
    }

    #[test]
    fn fast_pure_encoded_bytes_matches_encoder_across_targets_and_guards() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let arch = target.architecture;
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, arch).unwrap();
            let schema = FastByteCostSchema::from_emit_rows(&rows);
            let mut nodes = vec![
                ENode::Const(0),
                ENode::Const(1),
                ENode::Const(0x7fff_ffff),
                ENode::Const(0x8000_0000),
                ENode::Const(0xffff_ffff),
                ENode::Const(0xffff_ffff_7fff_ffff),
                ENode::Const(0xffff_ffff_8000_0000),
                ENode::Const(0x1234_0000_5678_9abc),
                ENode::Add(EClassId(0), EClassId(1)),
                ENode::Add(EClassId(0), EClassId(0)),
                ENode::Sub(EClassId(0), EClassId(1)),
                ENode::Sub(EClassId(0), EClassId(0)),
                ENode::Mul(EClassId(0), EClassId(1)),
                ENode::Mul(EClassId(0), EClassId(0)),
                ENode::And(EClassId(0), EClassId(1)),
                ENode::Or(EClassId(0), EClassId(1)),
                ENode::Xor(EClassId(0), EClassId(1)),
                ENode::Not(EClassId(0)),
                ENode::Zext(EClassId(0), 8),
                ENode::Zext(EClassId(0), 16),
                ENode::Zext(EClassId(0), 32),
                ENode::Sext(EClassId(0), 8),
                ENode::Sext(EClassId(0), 16),
                ENode::Sext(EClassId(0), 32),
                ENode::AddImm(EClassId(0), 0),
                ENode::AddImm(EClassId(0), 1),
                ENode::AddImm(EClassId(0), 127),
                ENode::AddImm(EClassId(0), 128),
                ENode::AddImm(EClassId(0), -128),
                ENode::AddImm(EClassId(0), -129),
                ENode::SubImm(EClassId(0), 1),
                ENode::SubImm(EClassId(0), 128),
                ENode::SubImm(EClassId(0), 129),
                ENode::ShlImm(EClassId(0), 1),
                ENode::ShlImm(EClassId(0), 2),
                ENode::ShlImm(EClassId(0), 3),
                ENode::ShlImm(EClassId(0), 4),
                ENode::ShlImm(EClassId(0), 63),
                ENode::ShrUImm(EClassId(0), 1),
                ENode::ShrUImm(EClassId(0), 16),
                ENode::ShrSImm(EClassId(0), 1),
                ENode::ShrSImm(EClassId(0), 16),
                ENode::AndMask(EClassId(0), 7),
                ENode::AndMask(EClassId(0), 8),
                ENode::AndMask(EClassId(0), 31),
                ENode::VecZero,
            ];
            for node in nodes.drain(..) {
                let row = selected(target, node);
                let encoding = Encoding::of(arch, &row).unwrap();
                if let Some(fast) = fast_pure_encoded_bytes(&encoding, schema) {
                    assert_eq!(Some(fast), encoding.bytes(), "{target:?} {node:?}");
                }
            }
            for kind in [
                SelectedInstructionKind::RotateRightI32Immediate { shift: 1 },
                SelectedInstructionKind::RotateRightI32Immediate { shift: 16 },
                SelectedInstructionKind::RotateRightI32Immediate { shift: 0 },
                SelectedInstructionKind::RotateRightI32Immediate { shift: 32 },
                SelectedInstructionKind::RotateRightI64Immediate { shift: 1 },
                SelectedInstructionKind::RotateRightI64Immediate { shift: 16 },
                SelectedInstructionKind::RotateRightI64Immediate { shift: 64 },
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0x7f },
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xff },
                SelectedInstructionKind::BitwiseOrI64Immediate { mask: 0x7f },
                SelectedInstructionKind::BitwiseOrI64Immediate { mask: 0xff },
                SelectedInstructionKind::BitwiseXorI64Immediate { mask: 0x7f },
                SelectedInstructionKind::BitwiseXorI64Immediate { mask: 0x100 },
                SelectedInstructionKind::BitwiseXorI64Immediate { mask: 1u64 << 40 },
            ] {
                let mut row = selected(target, ENode::ShlImm(EClassId(0), 4));
                row.kind = kind;
                let encoding = Encoding::of(arch, &row).unwrap();
                if let Some(fast) = fast_pure_encoded_bytes(&encoding, schema) {
                    assert_eq!(Some(fast), encoding.bytes(), "{target:?} {kind:?}");
                } else {
                    assert!(
                        matches!(
                            kind,
                            SelectedInstructionKind::RotateRightI32Immediate { shift: 0 | 32 }
                                | SelectedInstructionKind::RotateRightI64Immediate { shift: 64 }
                                | SelectedInstructionKind::BitwiseXorI64Immediate {
                                    mask: 0x100_0000_0000
                                }
                        ) || (arch == Architecture::Aarch64
                            && matches!(
                                kind,
                                SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                                    | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                                    | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
                            )),
                        "unexpected fast-path miss for {target:?} {kind:?}"
                    );
                }
            }
            let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
            let accepted_fact = facts
                .exact_facts
                .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]));
            let exact_cases = [
                (
                    ENode::Add(EClassId(0), EClassId(1)),
                    SelectedInstructionKind::ExactAddI64 {
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::Sub(EClassId(0), EClassId(1)),
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::Mul(EClassId(0), EClassId(1)),
                    SelectedInstructionKind::ExactMultiplyI64 {
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::AddImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(1),
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::AddImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(0x1000),
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::AddImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(0x1001),
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::AddImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactAddI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::signed(-1),
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::SubImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactSubtractI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(1),
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::SubImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactSubtractI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(0x1000),
                        obligation,
                        accepted_fact,
                    },
                ),
                (
                    ENode::SubImm(EClassId(0), 1),
                    SelectedInstructionKind::ExactSubtractI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(0x1001),
                        obligation,
                        accepted_fact,
                    },
                ),
            ];
            for (template, kind) in exact_cases {
                let mut row = selected(target, template);
                row.kind = kind;
                let encoding = Encoding::of(arch, &row).unwrap();
                if let Some(fast) = fast_pure_encoded_bytes(&encoding, schema) {
                    assert_eq!(Some(fast), encoding.bytes(), "{target:?} {kind:?}");
                } else {
                    assert!(
                        matches!(
                            kind,
                            SelectedInstructionKind::ExactAddI64Immediate {
                                immediate: IMMEDIATE_NEG_1,
                                ..
                            }
                        ) || (arch == Architecture::Aarch64
                            && matches!(
                                kind,
                                SelectedInstructionKind::ExactAddI64Immediate {
                                    immediate: IMMEDIATE_0X1001,
                                    ..
                                } | SelectedInstructionKind::ExactSubtractI64Immediate {
                                    immediate: IMMEDIATE_0X1001,
                                    ..
                                }
                            )),
                        "unexpected exact fast-path miss for {target:?} {kind:?}"
                    );
                }
            }
            if arch == Architecture::Aarch64 {
                for kind in [
                    SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 },
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::Add,
                        shift_kind: selected_instructions::ShiftDirection::Left,
                        shift: 3,
                    },
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::BitwiseXor,
                        shift_kind: selected_instructions::ShiftDirection::RightUnsigned,
                        shift: 7,
                    },
                ] {
                    let mut row = selected(target, ENode::Add(EClassId(0), EClassId(1)));
                    row.kind = kind;
                    let encoding = Encoding::of(arch, &row).unwrap();
                    let fast = fast_pure_encoded_bytes(&encoding, schema)
                        .expect("aarch64 shifted alu fast path");
                    assert_eq!(Some(fast), encoding.bytes(), "{target:?} {kind:?}");
                }
                let madd_inst = selected(
                    target,
                    ENode::Madd {
                        lhs: EClassId(0),
                        rhs: EClassId(1),
                        addend: EClassId(2),
                    },
                );
                let encoding = Encoding::of(arch, &madd_inst).unwrap();
                let fast =
                    fast_pure_encoded_bytes(&encoding, schema).expect("aarch64 madd fast path");
                assert_eq!(Some(fast), encoding.bytes(), "{target:?} MultiplyAddI64");
            }
            // Wrong constraint key or operand class must fail closed to `None`.
            let mut wrong_key = selected(target, ENode::Add(EClassId(0), EClassId(1)));
            wrong_key.constraint = keys.copy_i64;
            let wrong_key_enc = Encoding::of(arch, &wrong_key).unwrap();
            assert_eq!(fast_pure_encoded_bytes(&wrong_key_enc, schema), None);

            let mut wrong_class = selected(target, ENode::Add(EClassId(0), EClassId(1)));
            wrong_class.operands[0].class = RegisterClassId(u16::MAX);
            let wrong_class_enc = Encoding::of(arch, &wrong_class).unwrap();
            assert_eq!(fast_pure_encoded_bytes(&wrong_class_enc, schema), None);
        }
    }
}
