// Resolves untied target constraint rows and builds selected instructions from
// extracted `ENode`s for `aegraph`.

use super::egraph::RegFileClass;
use super::egraph::{self, AeGraph, EClassId, ENode};
use super::liveness::row_safe_for_live_units;
use super::rewrites::{KnownFlagOutcome, TargetRewriteCaps};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterInstructionConstraint, RegisterUnitId,
};
use selected_instruction_analyses::machine_effects::machine_semantic_kind;
use selected_instructions::{
    SelectedConstraintKeys, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedOperand, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::Architecture;

pub(super) type KeyRow<'env> = (RegisterConstraintKey, &'env RegisterInstructionConstraint);

/// Resolved 128-bit vector constraint rows for pure SIMD e-node emission.
pub(super) struct VecEmitRows<'env> {
    pub(super) zero: Option<KeyRow<'env>>,
    pub(super) copy_128: Option<KeyRow<'env>>,
    pub(super) add_i16x8: Option<KeyRow<'env>>,
    pub(super) sub_i16x8: Option<KeyRow<'env>>,
    pub(super) mul_i16x8: Option<KeyRow<'env>>,
    pub(super) mul_add_i16x8: Option<KeyRow<'env>>,
    pub(super) sra_i16x8: Option<KeyRow<'env>>,
    pub(super) narrow_i16x8_u8x8: Option<KeyRow<'env>>,
    pub(super) add_u32x4: Option<KeyRow<'env>>,
    pub(super) sub_i32x4: Option<KeyRow<'env>>,
    pub(super) mul_i32x4: Option<KeyRow<'env>>,
    pub(super) add_f32x4: Option<KeyRow<'env>>,
    pub(super) sub_f32x4: Option<KeyRow<'env>>,
    pub(super) mul_f32x4: Option<KeyRow<'env>>,
    pub(super) fma_f32x4: Option<KeyRow<'env>>,
    pub(super) add_f64x2: Option<KeyRow<'env>>,
    pub(super) sub_f64x2: Option<KeyRow<'env>>,
    pub(super) mul_f64x2: Option<KeyRow<'env>>,
    pub(super) fma_f64x2: Option<KeyRow<'env>>,
    pub(super) xor_u64x2: Option<KeyRow<'env>>,
    pub(super) xor_u32x4: Option<KeyRow<'env>>,
    pub(super) and_u32x4: Option<KeyRow<'env>>,
    pub(super) or_u32x4: Option<KeyRow<'env>>,
    pub(super) and_i16x8: Option<KeyRow<'env>>,
    pub(super) widen_u8x8_i16x8: Option<KeyRow<'env>>,
    pub(super) widen_low_i16x8_i32x4: Option<KeyRow<'env>>,
    pub(super) widen_high_i16x8_i32x4: Option<KeyRow<'env>>,
    pub(super) pack_i32x4_pair_i16x8_sat: Option<KeyRow<'env>>,
    pub(super) sra_i32x4: Option<KeyRow<'env>>,
    pub(super) sat_add_i16x8: Option<KeyRow<'env>>,
    pub(super) sat_sub_i16x8: Option<KeyRow<'env>>,
}

pub(super) const fn materialize_boolean_kind(
    cond: selected_instructions::SelectI64Condition,
) -> Option<SelectedInstructionKind> {
    use selected_instructions::SelectI64Condition as C;
    match cond {
        C::Equal => Some(SelectedInstructionKind::MaterializeBooleanEqual),
        C::NotEqual => Some(SelectedInstructionKind::MaterializeBooleanNotEqual),
        C::U64LessThan => Some(SelectedInstructionKind::MaterializeBooleanU64LessThan),
        C::I64LessThan => Some(SelectedInstructionKind::MaterializeBooleanI64LessThan),
        C::U64LessOrEqual => Some(SelectedInstructionKind::MaterializeBooleanU64LessOrEqual),
        C::I64LessOrEqual => Some(SelectedInstructionKind::MaterializeBooleanI64LessOrEqual),
        C::U64GreaterOrEqual | C::I64GreaterOrEqual | C::U64GreaterThan | C::I64GreaterThan => None,
    }
}

/// Resolved target constraint rows used when emitting extracted `ENode`s.
pub(crate) struct EmitRows<'env> {
    pub(super) arch: Architecture,
    pub(super) vec128_class: Option<RegisterClassId>,
    pub(super) vec256_class: Option<RegisterClassId>,
    pub(super) vec512_class: Option<RegisterClassId>,
    pub(super) float_class: Option<RegisterClassId>,
    environment: &'env ValidatedTargetRegisterEnvironment,
    pub(super) mat_key: RegisterConstraintKey,
    pub(super) mat_row: &'env RegisterInstructionConstraint,
    pub(super) copy_key: RegisterConstraintKey,
    pub(super) copy_row: &'env RegisterInstructionConstraint,
    pub(super) add_key: RegisterConstraintKey,
    pub(super) add_row: &'env RegisterInstructionConstraint,
    pub(super) sub_key: RegisterConstraintKey,
    pub(super) sub_row: &'env RegisterInstructionConstraint,
    pub(super) mul_key: RegisterConstraintKey,
    pub(super) mul_row: &'env RegisterInstructionConstraint,
    pub(super) ext_key: RegisterConstraintKey,
    pub(super) ext_row: &'env RegisterInstructionConstraint,
    pub(super) mul_imm_key: Option<KeyRow<'env>>,
    pub(super) add_imm_key: Option<KeyRow<'env>>,
    pub(super) sub_imm_key: Option<KeyRow<'env>>,
    pub(super) madd_key: Option<KeyRow<'env>>,
    pub(super) select_key: Option<KeyRow<'env>>,
    pub(super) materialize_boolean_key: Option<KeyRow<'env>>,
    pub(super) vec: VecEmitRows<'env>,
}

impl<'env> EmitRows<'env> {
    pub(crate) fn resolve(
        env: &'env ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
        arch: Architecture,
    ) -> Option<Self> {
        let resolve_opt =
            |key: Option<RegisterConstraintKey>, arity: usize| -> Option<KeyRow<'env>> {
                key.and_then(|constraint_key| {
                    env.constraint(constraint_key)
                        .filter(|row| is_untied(row, arity))
                        .map(|row| (constraint_key, row))
                })
            };
        let mat_row = env.constraint(keys.materialize_i64)?;
        let copy_row = env.constraint(keys.copy_i64)?;
        let add_row = env.constraint(keys.add_i64)?;
        let sub_row = env.constraint(keys.subtract_i64)?;
        let mul_row = env.constraint(keys.multiply_i64)?;
        let ext_row = env.constraint(keys.extend_integer_word)?;
        if !is_untied(mat_row, 1)
            || !is_untied(copy_row, 2)
            || !is_untied(add_row, 3)
            || !is_untied(sub_row, 3)
            || !is_untied(mul_row, 3)
            || !is_untied(ext_row, 2)
        {
            return None;
        }
        let mul_imm_key = keys.multiply_i64_immediate.and_then(|key| {
            env.constraint(key)
                .filter(|row| is_untied(row, 2))
                .map(|row| (key, row))
        });
        let add_imm_key = env
            .constraint(keys.add_i64_immediate)
            .filter(|row| is_untied(row, 2))
            .map(|row| (keys.add_i64_immediate, row));
        let sub_imm_key = env
            .constraint(keys.subtract_i64_immediate)
            .filter(|row| is_untied(row, 2))
            .map(|row| (keys.subtract_i64_immediate, row));
        let madd_key = (arch == Architecture::Aarch64)
            .then(|| resolve_opt(keys.multiply_add_i64, 4))
            .flatten();
        let select_key = resolve_opt(keys.select_i64, 3);
        let materialize_boolean_key = env
            .constraint(keys.materialize_boolean)
            .filter(|row| {
                is_untied(row, 1)
                    && row.operands[0].class == mat_row.operands[0].class
                    && row.implicit_defs.is_empty()
                    && row.clobbers.is_empty()
                    && select_key.is_some_and(|(_, select_row)| {
                        row.implicit_uses == select_row.implicit_uses
                    })
            })
            .map(|row| (keys.materialize_boolean, row));
        let vec = VecEmitRows {
            zero: resolve_opt(keys.packed_materialize_zero, 1),
            copy_128: resolve_opt(keys.packed_copy_128_reg, 2),
            add_i16x8: resolve_opt(keys.packed_add_i16x8_reg, 3),
            sub_i16x8: resolve_opt(keys.packed_sub_i16x8_reg, 3),
            mul_i16x8: resolve_opt(keys.packed_mul_i16x8_reg, 3),
            mul_add_i16x8: resolve_opt(keys.packed_mul_add_i16x8_reg, 4),
            sra_i16x8: resolve_opt(keys.packed_shift_right_i16x8_reg, 2),
            narrow_i16x8_u8x8: resolve_opt(keys.packed_narrow_i16x8_to_u8x8_saturating_reg, 2),
            add_u32x4: resolve_opt(keys.packed_add_u32x4_reg, 3),
            sub_i32x4: resolve_opt(keys.packed_sub_i32x4_reg, 3),
            mul_i32x4: resolve_opt(keys.packed_mul_i32x4_reg, 3),
            add_f32x4: resolve_opt(keys.packed_add_f32x4_reg, 3),
            sub_f32x4: resolve_opt(keys.packed_sub_f32x4_reg, 3),
            mul_f32x4: resolve_opt(keys.packed_mul_f32x4_reg, 3),
            fma_f32x4: resolve_opt(keys.packed_fma_f32x4_reg, 4),
            add_f64x2: resolve_opt(keys.packed_add_f64x2_reg, 3),
            sub_f64x2: resolve_opt(keys.packed_sub_f64x2_reg, 3),
            mul_f64x2: resolve_opt(keys.packed_mul_f64x2_reg, 3),
            fma_f64x2: resolve_opt(keys.packed_fma_f64x2_reg, 4),
            xor_u64x2: resolve_opt(keys.packed_bit_xor_u64x2_reg, 3),
            xor_u32x4: resolve_opt(keys.packed_bit_xor_u32x4_reg, 3),
            and_u32x4: resolve_opt(keys.packed_bit_and_u32x4_reg, 3),
            or_u32x4: resolve_opt(keys.packed_bit_or_u32x4_reg, 3),
            and_i16x8: resolve_opt(keys.packed_bit_and_i16x8_reg, 3),
            widen_u8x8_i16x8: resolve_opt(keys.packed_widen_u8x8_to_i16x8_reg, 2),
            widen_low_i16x8_i32x4: resolve_opt(keys.packed_widen_low_i16x8_to_i32x4_reg, 2),
            widen_high_i16x8_i32x4: resolve_opt(keys.packed_widen_high_i16x8_to_i32x4_reg, 2),
            pack_i32x4_pair_i16x8_sat: resolve_opt(
                keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg,
                3,
            ),
            sra_i32x4: resolve_opt(keys.packed_shift_right_i32x4_reg, 2),
            sat_add_i16x8: resolve_opt(keys.packed_saturating_add_i16x8_reg, 3),
            sat_sub_i16x8: resolve_opt(keys.packed_saturating_sub_i16x8_reg, 3),
        };
        let vec128_class = vec
            .copy_128
            .map(|(_, row)| row.operands[0].class)
            .or_else(|| vec.zero.map(|(_, row)| row.operands[0].class));
        let copy_class = |key| Some(resolve_opt(key, 2)?.1.operands[1].class);
        Some(Self {
            arch,
            vec128_class,
            vec256_class: copy_class(keys.packed_copy_256_reg),
            vec512_class: copy_class(keys.packed_copy_512_reg),
            float_class: copy_class(keys.copy_float64),
            environment: env,
            mat_key: keys.materialize_i64,
            mat_row,
            copy_key: keys.copy_i64,
            copy_row,
            add_key: keys.add_i64,
            add_row,
            sub_key: keys.subtract_i64,
            sub_row,
            mul_key: keys.multiply_i64,
            mul_row,
            ext_key: keys.extend_integer_word,
            ext_row,
            mul_imm_key,
            add_imm_key,
            sub_imm_key,
            madd_key,
            select_key,
            materialize_boolean_key,
            vec,
        })
    }

    pub(super) fn bank(&self, class: RegisterClassId) -> Option<RegFileClass> {
        if self.mat_row.operands[0].class == class {
            Some(RegFileClass::Gpr)
        } else if self.vec128_class == Some(class) {
            Some(RegFileClass::Vec128)
        } else if self.vec256_class == Some(class) {
            Some(RegFileClass::Vec256)
        } else if self.vec512_class == Some(class) {
            Some(RegFileClass::Vec512)
        } else if self.float_class == Some(class) {
            Some(RegFileClass::Float64)
        } else {
            None
        }
    }

    // XMM is shared by scalar floats and vectors. Preserve the selected
    // carrier for scratch registers and choose the matching copy instruction.
    pub(super) fn value_bank(&self, register: &VirtualRegister) -> Option<RegFileClass> {
        if self.float_class == Some(register.class)
            && let ScalarType::IeeeFloat(format) = register.scalar_type
        {
            return Some(match format {
                selected_instructions::IeeeFloatFormat::Binary32 => RegFileClass::Float32,
                selected_instructions::IeeeFloatFormat::Binary64 => RegFileClass::Float64,
            });
        }
        self.bank(register.class)
    }

    pub(super) fn selected_row(&self, kind: SelectedInstructionKind) -> Option<KeyRow<'env>> {
        let key = self
            .environment
            .selected_keys_ref()
            .for_semantic(machine_semantic_kind(kind))?;
        let row = self.environment.constraint(key)?;
        (is_untied(row, row.operands.len()) && row.implicit_defs.is_empty()).then_some((key, row))
    }

    pub(super) fn rewrite_caps(
        &self,
        live_units: &[RegisterUnitId],
        known_flags: Option<KnownFlagOutcome>,
    ) -> TargetRewriteCaps {
        let add_safe = row_safe_for_live_units(self.add_row, live_units);
        let ext_safe = row_safe_for_live_units(self.ext_row, live_units);
        let max_add_shifted_left = if !add_safe {
            0
        } else {
            match self.arch {
                Architecture::Aarch64 => 63,
                Architecture::X86_64 => 3,
                Architecture::Alpha
                | Architecture::Riscv64
                | Architecture::Wasm32
                | Architecture::Wasm64 => 0,
            }
        };
        TargetRewriteCaps {
            max_add_shifted_left,
            has_madd: self
                .madd_key
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_select_transform: self.arch == Architecture::Aarch64
                && self
                    .select_key
                    .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_materialize_boolean: self
                .materialize_boolean_key
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_shifted_alu: self.arch == Architecture::Aarch64 && add_safe,
            has_mul_imm: self
                .mul_imm_key
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_add_imm: self
                .add_imm_key
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            architecture: self.arch,
            has_sub_imm: self
                .sub_imm_key
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            can_introduce_shift_or_mask: ext_safe,
            has_vec_mul_add_i16x8: self.arch == Architecture::Aarch64
                && self
                    .vec
                    .mul_add_i16x8
                    .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_mul_add_i32x4: self.arch == Architecture::Aarch64
                && self
                    .vec
                    .fma_f32x4
                    .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_sra_narrow_u8x8: self.arch == Architecture::Aarch64
                && self
                    .vec
                    .narrow_i16x8_u8x8
                    .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_sse_zero: self
                .selected_row(SelectedInstructionKind::PackedSseMaterializeZero)
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_wide_zero: self
                .selected_row(SelectedInstructionKind::PackedMaterializeZero256)
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_zmm_zero: self
                .selected_row(SelectedInstructionKind::PackedMaterializeZero512)
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_zero: self
                .vec
                .zero
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_add_i16x8: self
                .vec
                .add_i16x8
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_sub_i16x8: self
                .vec
                .sub_i16x8
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_mul_i16x8: self
                .vec
                .mul_i16x8
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_sra_i16x8: self
                .vec
                .sra_i16x8
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            has_vec_pack_i32x4_to_i16x8: self
                .vec
                .pack_i32x4_pair_i16x8_sat
                .is_some_and(|(_, row)| row_safe_for_live_units(row, live_units)),
            known_flags,
        }
    }

    pub(super) fn supports_unsigned_field(&self, shift: u8, width: u8) -> bool {
        self.arch == Architecture::Aarch64 && egraph::valid_extract(shift, width)
    }

    #[cfg(test)]
    pub(super) fn can_emit_node(&self, node: ENode, live_units: &[RegisterUnitId]) -> bool {
        self.can_emit_form(&[], node, live_units)
    }

    pub(super) fn can_emit_form(
        &self,
        forms: &[SelectedInstructionKind],
        node: ENode,
        live_units: &[RegisterUnitId],
    ) -> bool {
        let row = match node {
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..) => return true,
            ENode::Const(_) => self.mat_row,
            ENode::Add(_, _) => self.add_row,
            ENode::Sub(_, _) | ENode::And(_, _) | ENode::Or(_, _) | ENode::Xor(_, _) => {
                self.sub_row
            }
            ENode::Mul(_, _) => self.mul_row,
            ENode::MulImm(..) => match self.mul_imm_key {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::AddImm(_, offset) => match self.add_imm_key {
                Some((_, row))
                    if register_environment::admits_scalar_add_offset(self.arch, offset) =>
                {
                    row
                }
                _ => return false,
            },
            ENode::SubImm(_, value) => match self.sub_imm_key {
                Some((_, row))
                    if register_environment::admits_scalar_unsigned_immediate(
                        self.arch,
                        u64::from(value),
                    ) =>
                {
                    row
                }
                _ => return false,
            },
            ENode::AddShiftedLeft { shift, .. } => {
                let max_shift = match self.arch {
                    Architecture::Aarch64 => 63,
                    Architecture::X86_64 => 3,
                    Architecture::Alpha
                    | Architecture::Riscv64
                    | Architecture::Wasm32
                    | Architecture::Wasm64 => 0,
                };
                if shift == 0 || shift > max_shift {
                    return false;
                }
                self.add_row
            }
            ENode::ShiftedAlu { shift, .. } => {
                if self.arch != Architecture::Aarch64 || !(1..=63).contains(&shift) {
                    return false;
                }
                self.add_row
            }
            ENode::Madd { .. } => match self.madd_key {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::ShlImm(_, shift) | ENode::ShrUImm(_, shift) | ENode::ShrSImm(_, shift) => {
                if !(1..=63).contains(&shift) {
                    return false;
                }
                self.ext_row
            }
            ENode::ExtractBits(_, shift, width) => {
                if !self.supports_unsigned_field(shift, width) {
                    return false;
                }
                self.ext_row
            }
            ENode::AndMask(_, width) => {
                let max_width = match self.arch {
                    Architecture::Aarch64 => 63,
                    Architecture::X86_64 => 31,
                    Architecture::Alpha
                    | Architecture::Riscv64
                    | Architecture::Wasm32
                    | Architecture::Wasm64 => {
                        return false;
                    }
                };
                if !(1..=max_width).contains(&width) {
                    return false;
                }
                self.ext_row
            }
            ENode::Zext(_, width) | ENode::Sext(_, width)
                if !egraph::valid_extension_width(width) =>
            {
                return false;
            }
            ENode::Not(_) | ENode::Zext(_, _) | ENode::Sext(_, _) => self.copy_row,
            ENode::Select { .. } => match self.select_key {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::MaterializeBool(cond) => {
                if materialize_boolean_kind(cond).is_none() {
                    return false;
                }
                match self.materialize_boolean_key {
                    Some((_, row)) => row,
                    None => return false,
                }
            }
            ENode::PureOp(operation, _) => match self.selected_row(operation.kind(forms)) {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecZero => match self.vec.zero {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecAddI16x8(..) => match self.vec.add_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSubI16x8(..) => match self.vec.sub_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecMulI16x8(..) => match self.vec.mul_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecMulAddI16x8 { .. } | ENode::VecMulSubI16x8 { .. } => {
                match self.vec.mul_add_i16x8 {
                    Some((_, row)) => row,
                    None => return false,
                }
            }
            ENode::VecSraI16x8(_, count) => {
                if !(1..=16).contains(&count) {
                    return false;
                }
                match self.vec.sra_i16x8 {
                    Some((_, row)) => row,
                    None => return false,
                }
            }
            ENode::VecNarrowI16x8ToU8x8Sat(_) => match self.vec.narrow_i16x8_u8x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSraNarrowI16x8ToU8x8Sat(_, count) => {
                if self.arch != Architecture::Aarch64 || !(1..=8).contains(&count) {
                    return false;
                }
                match self.vec.narrow_i16x8_u8x8 {
                    Some((_, row)) => row,
                    None => return false,
                }
            }
            ENode::VecAddU32x4(..) => match self.vec.add_u32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSubI32x4(..) => match self.vec.sub_i32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecMulI32x4(..) => match self.vec.mul_i32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecMulAddI32x4 { .. } | ENode::VecMulSubI32x4 { .. } => {
                if self.arch != Architecture::Aarch64 {
                    return false;
                }
                match self.vec.fma_f32x4 {
                    Some((_, row)) => row,
                    None => return false,
                }
            }
            ENode::VecAddF32x4(..) => match self.vec.add_f32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSubF32x4(..) => match self.vec.sub_f32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecMulF32x4(..) => match self.vec.mul_f32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecFmaF32x4 { .. } => match self.vec.fma_f32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecAddF64x2(..) => match self.vec.add_f64x2 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSubF64x2(..) => match self.vec.sub_f64x2 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecMulF64x2(..) => match self.vec.mul_f64x2 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecFmaF64x2 { .. } => match self.vec.fma_f64x2 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecXorU64x2(..) => match self.vec.xor_u64x2 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecXorU32x4(..) => match self.vec.xor_u32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecAndU32x4(..) => match self.vec.and_u32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecOrU32x4(..) => match self.vec.or_u32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecAndI16x8(..) => match self.vec.and_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecWidenU8x8ToI16x8(_) => match self.vec.widen_u8x8_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecWidenLowI16x8ToI32x4(_) => match self.vec.widen_low_i16x8_i32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecWidenHighI16x8ToI32x4(_) => match self.vec.widen_high_i16x8_i32x4 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecPackI32x4PairToI16x8Sat(..) => match self.vec.pack_i32x4_pair_i16x8_sat {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSraI32x4(_, count) => {
                if !(1..=31).contains(&count) {
                    return false;
                }
                match self.vec.sra_i32x4 {
                    Some((_, row)) => row,
                    None => return false,
                }
            }
            ENode::VecSatAddI16x8(..) => match self.vec.sat_add_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
            ENode::VecSatSubI16x8(..) => match self.vec.sat_sub_i16x8 {
                Some((_, row)) => row,
                None => return false,
            },
        };
        row_safe_for_live_units(row, live_units)
    }

    pub(super) fn build_copy(
        &self,
        source: VirtualRegisterId,
        destination: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id,
            kind: SelectedInstructionKind::CopyI64,
            constraint: self.copy_key,
            operands: make_operands(self.copy_row, &[source, destination]).into(),
            implicit_uses: self.copy_row.implicit_uses.as_slice().into(),
            implicit_defs: self.copy_row.implicit_defs.as_slice().into(),
            clobbers: self.copy_row.clobbers.as_slice().into(),
            provenance,
        }
    }

    #[cfg(test)]
    pub(super) fn build_vec_copy(
        &self,
        source: VirtualRegisterId,
        destination: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
    ) -> Option<SelectedInstruction> {
        self.build_vector_copy(
            egraph::RegFileClass::Vec128,
            source,
            destination,
            id,
            provenance,
        )
    }

    pub(super) fn build_vector_copy(
        &self,
        bank: egraph::RegFileClass,
        source: VirtualRegisterId,
        destination: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
    ) -> Option<SelectedInstruction> {
        let (kind, (key, row)) = match bank {
            egraph::RegFileClass::Vec128 => (
                SelectedInstructionKind::PackedCopy128Reg,
                self.vec.copy_128?,
            ),
            egraph::RegFileClass::Vec256 => (
                SelectedInstructionKind::PackedCopy256Reg,
                self.selected_row(SelectedInstructionKind::PackedCopy256Reg)?,
            ),
            RegFileClass::Vec512 => (
                SelectedInstructionKind::PackedCopy512Reg,
                self.selected_row(SelectedInstructionKind::PackedCopy512Reg)?,
            ),
            RegFileClass::Float32 | RegFileClass::Float64 => (
                SelectedInstructionKind::CopyFloat64,
                self.selected_row(SelectedInstructionKind::CopyFloat64)?,
            ),
            egraph::RegFileClass::Gpr => return None,
        };
        Some(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, &[source, destination]).into(),
            implicit_uses: row.implicit_uses.as_slice().into(),
            implicit_defs: row.implicit_defs.as_slice().into(),
            clobbers: row.clobbers.as_slice().into(),
            provenance,
        })
    }

    #[cfg(test)]
    pub(super) fn build_instruction(
        &self,
        node: ENode,
        destination: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
        resolve: impl FnMut(EClassId) -> Option<VirtualRegisterId>,
    ) -> Option<SelectedInstruction> {
        self.build_form(&[], node, destination, id, provenance, resolve)
    }

    pub(super) fn build_form(
        &self,
        forms: &[SelectedInstructionKind],
        node: ENode,
        destination: VirtualRegisterId,
        id: SelectedInstructionId,
        provenance: SelectedInstructionProvenance,
        mut resolve: impl FnMut(EClassId) -> Option<VirtualRegisterId>,
    ) -> Option<SelectedInstruction> {
        let make = |kind: SelectedInstructionKind,
                    key: RegisterConstraintKey,
                    row: &RegisterInstructionConstraint,
                    regs: &[VirtualRegisterId]| {
            SelectedInstruction {
                id,
                kind,
                constraint: key,
                operands: make_operands(row, regs).into(),
                implicit_uses: row.implicit_uses.as_slice().into(),
                implicit_defs: row.implicit_defs.as_slice().into(),
                clobbers: row.clobbers.as_slice().into(),
                provenance,
            }
        };

        Some(match node {
            ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..) => return None,
            ENode::Const(value) => make(
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(value)),
                },
                self.mat_key,
                self.mat_row,
                &[destination],
            ),
            ENode::Add(left, right) => make(
                SelectedInstructionKind::WrappingAddI64,
                self.add_key,
                self.add_row,
                &[resolve(left)?, resolve(right)?, destination],
            ),
            ENode::Sub(left, right) => make(
                SelectedInstructionKind::WrappingSubtractI64,
                self.sub_key,
                self.sub_row,
                &[resolve(left)?, resolve(right)?, destination],
            ),
            ENode::Mul(left, right) => make(
                SelectedInstructionKind::WrappingMultiplyI64,
                self.mul_key,
                self.mul_row,
                &[resolve(left)?, resolve(right)?, destination],
            ),
            ENode::MulImm(source, immediate) => {
                let (key, row) = self.mul_imm_key?;
                make(
                    SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate },
                    key,
                    row,
                    &[resolve(source)?, destination],
                )
            }
            ENode::AddImm(operand, offset) => {
                let (key, row) = self.add_imm_key?;
                make(
                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::SubImm(operand, imm) => {
                let (key, row) = self.sub_imm_key?;
                make(
                    SelectedInstructionKind::WrappingSubtractI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(imm)),
                    },
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::AddShiftedLeft { base, index, shift } => make(
                SelectedInstructionKind::AddShiftedLeftI64 { shift },
                self.add_key,
                self.add_row,
                &[resolve(base)?, resolve(index)?, destination],
            ),
            ENode::ShiftedAlu {
                op,
                dir,
                lhs,
                rhs,
                shift,
            } => make(
                SelectedInstructionKind::ShiftedAluI64 {
                    op,
                    shift_kind: dir,
                    shift,
                },
                self.add_key,
                self.add_row,
                &[resolve(lhs)?, resolve(rhs)?, destination],
            ),
            ENode::Madd { lhs, rhs, addend } => {
                let (key, row) = self.madd_key?;
                make(
                    SelectedInstructionKind::MultiplyAddI64,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, destination],
                )
            }
            ENode::ShlImm(operand, shift) => make(
                SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(operand)?, destination],
            ),
            ENode::ShrUImm(operand, shift) => make(
                SelectedInstructionKind::ShiftRightU64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(operand)?, destination],
            ),
            ENode::ShrSImm(operand, shift) => make(
                SelectedInstructionKind::ShiftRightI64Immediate { shift },
                self.ext_key,
                self.ext_row,
                &[resolve(operand)?, destination],
            ),
            ENode::And(left, right) => make(
                SelectedInstructionKind::BitwiseAndI64,
                self.sub_key,
                self.sub_row,
                &[resolve(left)?, resolve(right)?, destination],
            ),
            ENode::Or(left, right) => make(
                SelectedInstructionKind::BitwiseOrI64,
                self.sub_key,
                self.sub_row,
                &[resolve(left)?, resolve(right)?, destination],
            ),
            ENode::Xor(left, right) => make(
                SelectedInstructionKind::BitwiseXorI64,
                self.sub_key,
                self.sub_row,
                &[resolve(left)?, resolve(right)?, destination],
            ),
            ENode::Not(operand) => make(
                SelectedInstructionKind::BitwiseNotI64,
                self.copy_key,
                self.copy_row,
                &[resolve(operand)?, destination],
            ),
            ENode::ExtractBits(input, shift, width) => {
                if !self.supports_unsigned_field(shift, width) {
                    return None;
                }
                make(
                    SelectedInstructionKind::ExtractBitsU64 { shift, width },
                    self.ext_key,
                    self.ext_row,
                    &[resolve(input)?, destination],
                )
            }
            ENode::AndMask(operand, width) => make(
                SelectedInstructionKind::BitwiseAndI64Mask { width },
                self.ext_key,
                self.ext_row,
                &[resolve(operand)?, destination],
            ),
            ENode::Zext(operand, bits) => {
                let kind = match bits {
                    8 => SelectedInstructionKind::ZeroExtendU8,
                    16 => SelectedInstructionKind::ZeroExtendU16,
                    32 => SelectedInstructionKind::ZeroExtendU32,
                    _ => return None,
                };
                make(
                    kind,
                    self.copy_key,
                    self.copy_row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::Sext(operand, bits) => {
                let kind = match bits {
                    8 => SelectedInstructionKind::SignExtendI8,
                    16 => SelectedInstructionKind::SignExtendI16,
                    32 => SelectedInstructionKind::SignExtendI32,
                    _ => return None,
                };
                make(
                    kind,
                    self.copy_key,
                    self.copy_row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::Select {
                transform,
                cond,
                true_val,
                false_val,
            } => {
                let (key, row) = self.select_key?;
                let kind = match transform {
                    Some(transform) => SelectedInstructionKind::SelectTransformedI64 {
                        condition: cond,
                        transform,
                    },
                    None => SelectedInstructionKind::SelectI64 { condition: cond },
                };
                make(
                    kind,
                    key,
                    row,
                    &[resolve(true_val)?, resolve(false_val)?, destination],
                )
            }
            ENode::MaterializeBool(cond) => {
                let (key, row) = self.materialize_boolean_key?;
                let kind = materialize_boolean_kind(cond)?;
                make(kind, key, row, &[destination])
            }
            ENode::PureOp(operation, children) => {
                let kind = operation.kind(forms);
                let (key, row) = self.selected_row(kind)?;
                if row.operands.len() != operation.arity() + 1 {
                    return None;
                }
                let mut registers = [destination; 4];
                for index in 0..operation.arity() {
                    registers[index] = resolve(children[index])?;
                }
                make(kind, key, row, &registers[..=operation.arity()])
            }
            ENode::VecZero => {
                let (key, row) = self.vec.zero?;
                make(
                    SelectedInstructionKind::PackedMaterializeZero,
                    key,
                    row,
                    &[destination],
                )
            }
            ENode::VecAddI16x8(left, right) => {
                let (key, row) = self.vec.add_i16x8?;
                make(
                    SelectedInstructionKind::PackedAddI16x8Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecSubI16x8(left, right) => {
                let (key, row) = self.vec.sub_i16x8?;
                make(
                    SelectedInstructionKind::PackedSubI16x8Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecMulI16x8(left, right) => {
                let (key, row) = self.vec.mul_i16x8?;
                make(
                    SelectedInstructionKind::PackedMulI16x8Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecMulAddI16x8 { lhs, rhs, addend } => {
                let (key, row) = self.vec.mul_add_i16x8?;
                make(
                    SelectedInstructionKind::PackedMulAddI16x8Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, destination],
                )
            }
            ENode::VecMulSubI16x8 { lhs, rhs, minuend } => {
                let (key, row) = self.vec.mul_add_i16x8?;
                make(
                    SelectedInstructionKind::PackedMulSubI16x8Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(minuend)?, destination],
                )
            }
            ENode::VecSraI16x8(operand, count) => {
                let (key, row) = self.vec.sra_i16x8?;
                make(
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count },
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecNarrowI16x8ToU8x8Sat(operand) => {
                let (key, row) = self.vec.narrow_i16x8_u8x8?;
                make(
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecSraNarrowI16x8ToU8x8Sat(operand, count) => {
                let (key, row) = self.vec.narrow_i16x8_u8x8?;
                make(
                    SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                        count,
                    },
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecAddU32x4(left, right) => {
                let (key, row) = self.vec.add_u32x4?;
                make(
                    SelectedInstructionKind::PackedAddU32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecSubI32x4(left, right) => {
                let (key, row) = self.vec.sub_i32x4?;
                make(
                    SelectedInstructionKind::PackedSubI32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecMulI32x4(left, right) => {
                let (key, row) = self.vec.mul_i32x4?;
                make(
                    SelectedInstructionKind::PackedMulI32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecMulAddI32x4 { lhs, rhs, addend } => {
                let (key, row) = self.vec.fma_f32x4?;
                make(
                    SelectedInstructionKind::PackedMulAddI32x4Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(addend)?, destination],
                )
            }
            ENode::VecMulSubI32x4 { lhs, rhs, minuend } => {
                if self.arch != Architecture::Aarch64 {
                    return None;
                }
                let (key, row) = self.vec.fma_f32x4?;
                make(
                    SelectedInstructionKind::PackedMulSubI32x4Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(minuend)?, destination],
                )
            }
            ENode::VecAddF32x4(left, right) => {
                let (key, row) = self.vec.add_f32x4?;
                make(
                    SelectedInstructionKind::PackedAddF32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecSubF32x4(left, right) => {
                let (key, row) = self.vec.sub_f32x4?;
                make(
                    SelectedInstructionKind::PackedSubF32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecMulF32x4(left, right) => {
                let (key, row) = self.vec.mul_f32x4?;
                make(
                    SelectedInstructionKind::PackedMulF32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecFmaF32x4 { lhs, rhs, acc } => {
                let (key, row) = self.vec.fma_f32x4?;
                make(
                    SelectedInstructionKind::PackedFmaF32x4Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(acc)?, destination],
                )
            }
            ENode::VecAddF64x2(left, right) => {
                let (key, row) = self.vec.add_f64x2?;
                make(
                    SelectedInstructionKind::PackedAddF64x2Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecSubF64x2(left, right) => {
                let (key, row) = self.vec.sub_f64x2?;
                make(
                    SelectedInstructionKind::PackedSubF64x2Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecMulF64x2(left, right) => {
                let (key, row) = self.vec.mul_f64x2?;
                make(
                    SelectedInstructionKind::PackedMulF64x2Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecFmaF64x2 { lhs, rhs, acc } => {
                let (key, row) = self.vec.fma_f64x2?;
                make(
                    SelectedInstructionKind::PackedFmaF64x2Reg,
                    key,
                    row,
                    &[resolve(lhs)?, resolve(rhs)?, resolve(acc)?, destination],
                )
            }
            ENode::VecXorU64x2(left, right) => {
                let (key, row) = self.vec.xor_u64x2?;
                make(
                    SelectedInstructionKind::PackedBitXorU64x2Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecXorU32x4(left, right) => {
                let (key, row) = self.vec.xor_u32x4?;
                make(
                    SelectedInstructionKind::PackedBitXorU32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecAndU32x4(left, right) => {
                let (key, row) = self.vec.and_u32x4?;
                make(
                    SelectedInstructionKind::PackedBitAndU32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecOrU32x4(left, right) => {
                let (key, row) = self.vec.or_u32x4?;
                make(
                    SelectedInstructionKind::PackedBitOrU32x4Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecAndI16x8(left, right) => {
                let (key, row) = self.vec.and_i16x8?;
                make(
                    SelectedInstructionKind::PackedBitAndI16x8Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecWidenU8x8ToI16x8(operand) => {
                let (key, row) = self.vec.widen_u8x8_i16x8?;
                make(
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecWidenLowI16x8ToI32x4(operand) => {
                let (key, row) = self.vec.widen_low_i16x8_i32x4?;
                make(
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecWidenHighI16x8ToI32x4(operand) => {
                let (key, row) = self.vec.widen_high_i16x8_i32x4?;
                make(
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecPackI32x4PairToI16x8Sat(low, high) => {
                let (key, row) = self.vec.pack_i32x4_pair_i16x8_sat?;
                make(
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                    key,
                    row,
                    &[resolve(low)?, resolve(high)?, destination],
                )
            }
            ENode::VecSraI32x4(operand, count) => {
                let (key, row) = self.vec.sra_i32x4?;
                make(
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count },
                    key,
                    row,
                    &[resolve(operand)?, destination],
                )
            }
            ENode::VecSatAddI16x8(left, right) => {
                let (key, row) = self.vec.sat_add_i16x8?;
                make(
                    SelectedInstructionKind::PackedSaturatingAddI16x8Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
            ENode::VecSatSubI16x8(left, right) => {
                let (key, row) = self.vec.sat_sub_i16x8?;
                make(
                    SelectedInstructionKind::PackedSaturatingSubI16x8Reg,
                    key,
                    row,
                    &[resolve(left)?, resolve(right)?, destination],
                )
            }
        })
    }
}

// A destination may require early clobber. Its constraint is preserved by
// make_operands, so allocation will keep it disjoint from the inputs.
pub(super) fn is_untied(row: &RegisterInstructionConstraint, arity: usize) -> bool {
    arity >= 1
        && row.operands.len() == arity
        && row
            .operands
            .iter()
            .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
        && row.operands[..arity - 1].iter().all(|operand| {
            !operand.early_clobber && operand.access == register_model::RegisterOperandAccess::Use
        })
        && row.operands[arity - 1].access == register_model::RegisterOperandAccess::Def
}

pub(super) fn make_operands(
    row: &RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    row.operands
        .iter()
        .zip(registers.iter().copied())
        .map(|(spec, virtual_register)| SelectedOperand {
            operand: spec.operand,
            virtual_register,
            access: spec.access,
            class: spec.class,
            fixed_view: spec.fixed_view,
            tied_to: spec.tied_to,
            early_clobber: spec.early_clobber,
        })
        .collect()
}

/// A proof belongs to a particular operation and operands. Equality of the
/// result class alone cannot authorize a reassociated expression.
pub(super) fn checked_arithmetic_kind(
    graph: &AeGraph,
    checked: ENode,
    emitted: ENode,
    obligation: semantic_vocabulary::ObligationId,
    accepted_fact: optimization_core::AcceptedObligationFactIdentity,
) -> Option<SelectedInstructionKind> {
    use SelectedInstructionKind as Kind;
    let checked = checked.canonicalize(|class| graph.find_const(class));
    let emitted = emitted.canonicalize(|class| graph.find_const(class));
    let matches =
        |left, right, source, literal| left == source && graph.const_val(right) == Some(literal);
    let commuted = |left, right, source, literal| {
        matches(left, right, source, literal) || matches(right, left, source, literal)
    };
    Some(match (checked, emitted) {
        (ENode::Add(..), _) if checked == emitted => Kind::ExactAddI64 {
            obligation,
            accepted_fact,
        },
        (ENode::Sub(..), _) if checked == emitted => Kind::ExactSubtractI64 {
            obligation,
            accepted_fact,
        },
        (ENode::Mul(..), _) if checked == emitted => Kind::ExactMultiplyI64 {
            obligation,
            accepted_fact,
        },
        (ENode::Add(left, right), ENode::AddImm(source, offset))
            if offset >= 0 && commuted(left, right, source, offset as u64) =>
        {
            Kind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(offset as u128),
                obligation,
                accepted_fact,
            }
        }
        (ENode::Sub(left, right), ENode::SubImm(source, immediate))
            if matches(left, right, source, u64::from(immediate)) =>
        {
            Kind::ExactSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(u128::from(immediate)),
                obligation,
                accepted_fact,
            }
        }
        (ENode::Mul(left, right), ENode::MulImm(source, immediate))
            if commuted(left, right, source, i64::from(immediate) as u64) =>
        {
            Kind::ExactMultiplyI64Immediate {
                immediate,
                obligation,
                accepted_fact,
            }
        }
        _ => return None,
    })
}

pub(super) const fn integer_value_to_u64(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(unsigned_value) => {
            if unsigned_value <= u64::MAX as u128 {
                Some(unsigned_value as u64)
            } else {
                None
            }
        }
        IntegerValue::Signed(signed_value) => {
            if signed_value >= i64::MIN as i128 && signed_value <= i64::MAX as i128 {
                Some((signed_value as i64) as u64)
            } else {
                None
            }
        }
    }
}

pub(super) fn alloc_inst_id(next_inst_id: &mut u32) -> SelectedInstructionId {
    let id = SelectedInstructionId(*next_inst_id);
    *next_inst_id = next_inst_id.saturating_add(1);
    id
}

pub(super) fn alloc_scratch_vreg(
    next_vreg_id: &mut u32,
    class: RegisterClassId,
    bank: egraph::RegFileClass,
    defining_instruction: SelectedInstructionId,
    out: &mut Vec<VirtualRegister>,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id = next_vreg_id.saturating_add(1);
    let integer =
        |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
    let scalar_type = match bank {
        RegFileClass::Gpr => integer(64),
        RegFileClass::Vec128 => integer(128),
        RegFileClass::Vec256 => integer(256),
        RegFileClass::Vec512 => integer(512),
        RegFileClass::Float32 => {
            ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary32)
        }
        RegFileClass::Float64 => {
            ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64)
        }
    };
    out.push(VirtualRegister {
        id,
        scalar_type,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: defining_instruction,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    id
}

pub(super) fn merge_provenance_into(
    target: &mut SelectedInstructionProvenance,
    source: &SelectedInstructionProvenance,
) {
    if source.is_empty() {
        return;
    }
    target.extend_inlined_obligations(source.inlined_obligations().iter().copied());
    let source_data = source.as_data();
    if source_data.is_empty() {
        return;
    }
    let destination = &mut **target;
    for &operation in &source_data.operations {
        if !destination.operations.contains(&operation) {
            destination.operations.push(operation);
        }
    }
    for &value in &source_data.values {
        if !destination.values.contains(&value) {
            destination.values.push(value);
        }
    }
    for &edge in &source_data.edges {
        if !destination.edges.contains(&edge) {
            destination.edges.push(edge);
        }
    }
    for &obligation in &source_data.obligations {
        if !destination.obligations.contains(&obligation) {
            destination.obligations.push(obligation);
        }
    }
    for &work in &source_data.work {
        if let Some(existing) = destination
            .work
            .iter_mut()
            .find(|existing| existing.site == work.site)
        {
            existing.units = existing.units.saturating_add(work.units);
        } else {
            destination.work.push(work);
        }
    }
}
