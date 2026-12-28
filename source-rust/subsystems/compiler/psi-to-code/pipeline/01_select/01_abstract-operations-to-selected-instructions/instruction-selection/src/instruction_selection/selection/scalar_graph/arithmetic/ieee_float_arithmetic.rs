// Native IEEE-754 float register residency planning (`VECTOR128` / `FLOAT64`) and instruction selection.

use super::super::{LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId};
use crate::instruction_selection::selection::value_transport::{
    RequiredValues, is_dead_elidable_scalar,
};
use calling_conventions::{ValueClass, ValueLocation, ValuePlacement};
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarFunction,
    LegalizedScalarInstruction, LegalizedScalarTerminator,
};
use operation_evidence::provenance::ValueDefinitionSite;
use register_model::{RegisterClassId, RegisterConstraintKey};
use selected_instructions::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as FloatOp, SelectedConstraintKeys,
};
use semantic_vocabulary::{
    BlockId, ClosedScalarType, IeeeFloatComparisonOperation as Rel, IeeeFloatFormat, ValueId,
};

// Non-escaping IEEE-754 floats stay in float/vector SSA registers by type;
// register allocation handles spilling only under genuine register pressure.
const MAX_PURE_VEC_LIVE_AARCH64: usize = usize::MAX;
const MAX_PURE_VEC_LIVE_X86_64: usize = usize::MAX;
const MAX_ENTRY_VEC_PARAMS: usize = usize::MAX;
// Cache only recoverable FP copies within a barrier-free block. Eviction
// forgets a register, emitting no spill. A later use can reuse a float64
// definition or must move bits from the GPR again. Longer reuse distances
// also extend FP live ranges. Keep more room for arithmetic and packed
// values in the 16-register XMM bank than in the 32-register NEON bank.
// Vector-only definitions have no backing value and never enter this FIFO.
const MAX_LIVE_GPR_SHADOWS_AARCH64: usize = 12;
const MAX_LIVE_GPR_SHADOWS_X86_64: usize = 8;
pub(super) const MAX_FLOAT64_BLOCK_PARAMS_AARCH64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_INTRA_BLOCK_AARCH64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_ENTRY_PARAMS_AARCH64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_BLOCK_PARAMS_WIN64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_INTRA_BLOCK_WIN64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_ENTRY_PARAMS_WIN64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_BLOCK_PARAMS_X86_64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_INTRA_BLOCK_X86_64: usize = usize::MAX;
pub(super) const MAX_FLOAT64_ENTRY_PARAMS_X86_64: usize = usize::MAX;

#[derive(Clone, Copy)]
pub(crate) struct NativeFloatRegKeys {
    pub(crate) vec128_class: RegisterClassId, // Arithmetic bank (`VECTOR128` on x86-64, `FLOAT64` or `VECTOR128` on AArch64).
    pub(crate) float64_class: RegisterClassId, // Cross-block/call bank; equals `vec128_class` on unified targets.
    binary_key: RegisterConstraintKey,
    unary_key: RegisterConstraintKey,
    compare_key: RegisterConstraintKey,
    from_gpr32_kind: SelectedInstructionKind,
    from_gpr32_key: RegisterConstraintKey,
    to_gpr32_kind: SelectedInstructionKind,
    to_gpr32_key: RegisterConstraintKey,
    from_gpr64_kind: SelectedInstructionKind,
    from_gpr64_key: RegisterConstraintKey,
    to_gpr64_kind: SelectedInstructionKind,
    to_gpr64_key: RegisterConstraintKey,
    float64_to_vec128_key: Option<RegisterConstraintKey>, // None when `vec128_class == float64_class`.
    vec128_to_float64_key: Option<RegisterConstraintKey>, // None when `vec128_class == float64_class`.
    pub(crate) materialize_imm_key: Option<RegisterConstraintKey>,
    pub(crate) compare_flags_key: Option<RegisterConstraintKey>,
    pub(crate) copy_float64_key: Option<RegisterConstraintKey>,
    pub(crate) max_live_gpr_shadows: usize, // Cap on cached GPR->FP shadows in `LiveFloatRegisters` before FIFO eviction.
}

impl NativeFloatRegKeys {
    pub(crate) fn uses_float64(self) -> bool {
        self.vec128_class == self.float64_class
    }

    fn gpr_to_vec_for(
        self,
        scalar_type: ClosedScalarType,
    ) -> (SelectedInstructionKind, RegisterConstraintKey) {
        if scalar_type == ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32) {
            (self.from_gpr32_kind, self.from_gpr32_key)
        } else {
            (self.from_gpr64_kind, self.from_gpr64_key)
        }
    }

    fn vec_to_gpr_for(
        self,
        scalar_type: ClosedScalarType,
    ) -> (SelectedInstructionKind, RegisterConstraintKey) {
        if scalar_type == ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32) {
            (self.to_gpr32_kind, self.to_gpr32_key)
        } else {
            (self.to_gpr64_kind, self.to_gpr64_key)
        }
    }

    pub(crate) fn float64_bridge_to_arith(
        self,
    ) -> (SelectedInstructionKind, RegisterConstraintKey) {
        if self.uses_float64()
            && let Some(copy_key) = self.copy_float64_key
        {
            (SelectedInstructionKind::CopyFloat64, copy_key)
        } else {
            (
                SelectedInstructionKind::Float64ToVector128,
                self.float64_to_vec128_key
                    .expect("non-unified float64 path requires float64_to_vec128_key"),
            )
        }
    }

    pub(crate) fn arith_bridge_to_float64(
        self,
    ) -> (SelectedInstructionKind, RegisterConstraintKey) {
        if self.uses_float64()
            && let Some(copy_key) = self.copy_float64_key
        {
            (SelectedInstructionKind::CopyFloat64, copy_key)
        } else {
            (
                SelectedInstructionKind::Vector128ToFloat64,
                self.vec128_to_float64_key
                    .expect("non-unified float64 path requires vec128_to_float64_key"),
            )
        }
    }

    pub(crate) fn resolve(
        architecture: target::Architecture,
        keys: &SelectedConstraintKeys,
        catalog: &register_model::PreparedRegisterConstraintCatalog,
    ) -> Option<Self> {
        if !matches!(
            architecture,
            target::Architecture::Aarch64 | target::Architecture::X86_64
        ) {
            return None;
        }
        let binary_key = keys.scalar_float_binary_reg?;
        let unary_key = keys.scalar_float_unary_reg?;
        let compare_key = keys.scalar_float_compare_reg?;

        let binary_row = catalog.constraint(binary_key)?;
        let unary_row = catalog.constraint(unary_key)?;
        let compare_row = catalog.constraint(compare_key)?;
        let materialize_imm_key = keys.materialize_scalar_float_immediate.filter(|&key| {
            catalog
                .constraint(key)
                .is_some_and(|row| row.operands.len() == 1)
        });

        let vec128_class = binary_row.operands.first()?.class;
        let (float64_class, float64_to_vec128_key, vec128_to_float64_key) =
            if let (Some(f2v_key), Some(v2f_key)) =
                (keys.float64_to_vector128, keys.vector128_to_float64)
            {
                let f2v_row = catalog.constraint(f2v_key)?;
                let v2f_row = catalog.constraint(v2f_key)?;
                let f64_class = f2v_row.operands.first()?.class;
                if f64_class != vec128_class
                    && (f2v_row.operands.len() != 2
                        || f2v_row.operands[1].class != vec128_class
                        || v2f_row.operands.len() != 2
                        || v2f_row.operands[0].class != vec128_class
                        || v2f_row.operands[1].class != f64_class)
                {
                    return None;
                }
                (f64_class, Some(f2v_key), Some(v2f_key))
            } else {
                // Unified register class targets (such as x86-64 XMM) carry scalar
                // floats directly in `vec128_class` via `copy_float64`.
                let copy_key = keys.copy_float64?;
                let copy_row = catalog.constraint(copy_key)?;
                if copy_row.operands.len() != 2 || copy_row.operands[0].class != vec128_class {
                    return None;
                }
                (vec128_class, None, None)
            };
        let uses_float64 = vec128_class == float64_class;
        let (
            from_gpr32_kind,
            from_gpr32_key,
            to_gpr32_kind,
            to_gpr32_key,
            from_gpr64_kind,
            from_gpr64_key,
            to_gpr64_kind,
            to_gpr64_key,
        ) = if uses_float64 {
            (
                SelectedInstructionKind::BitsToFloat32,
                keys.bits_to_float32?,
                SelectedInstructionKind::Float32ToBits,
                keys.float32_to_bits?,
                SelectedInstructionKind::BitsToFloat64,
                keys.bits_to_float64?,
                SelectedInstructionKind::Float64ToBits,
                keys.float64_to_bits?,
            )
        } else {
            let from_key = keys.packed_from_gpr64_zero_extend?;
            let to_key = keys.packed_to_gpr64?;
            (
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                from_key,
                SelectedInstructionKind::PackedToGpr64,
                to_key,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                from_key,
                SelectedInstructionKind::PackedToGpr64,
                to_key,
            )
        };
        let from32_row = catalog.constraint(from_gpr32_key)?;
        let to32_row = catalog.constraint(to_gpr32_key)?;
        let from_row = catalog.constraint(from_gpr64_key)?;
        let to_row = catalog.constraint(to_gpr64_key)?;

        if binary_row.operands.len() != 3
            || binary_row.operands[1].class != vec128_class
            || binary_row.operands[2].class != vec128_class
            || unary_row.operands.len() != 2
            || unary_row.operands[0].class != vec128_class
            || unary_row.operands[1].class != vec128_class
            || compare_row.operands.len() != 3
            || compare_row.operands[0].class != vec128_class
            || compare_row.operands[1].class != vec128_class
            || from32_row.operands.len() != 2
            || from32_row.operands[1].class != vec128_class
            || to32_row.operands.len() != 2
            || to32_row.operands[0].class != vec128_class
            || from_row.operands.len() != 2
            || from_row.operands[1].class != vec128_class
            || to_row.operands.len() != 2
            || to_row.operands[0].class != vec128_class
        {
            return None;
        }
        let materialize_imm_key = materialize_imm_key.filter(|&key| {
            catalog
                .constraint(key)
                .and_then(|row| row.operands.first())
                .is_some_and(|operand| operand.class == vec128_class)
        });
        let compare_flags_key = keys.scalar_float_compare_flags.filter(|&key| {
            catalog.constraint(key).is_some_and(|row| {
                row.operands.len() == 2
                    && row.operands[0].class == vec128_class
                    && row.operands[1].class == vec128_class
            })
        });
        let copy_float64_key = if keys.float32_to_bits.is_some()
            && keys.float64_to_bits.is_some()
            && keys.bits_to_float32.is_some()
            && keys.bits_to_float64.is_some()
        {
            keys.copy_float64.filter(|&key| {
                catalog.constraint(key).is_some_and(|row| {
                    row.operands.len() == 2
                        && row.operands[0].class == float64_class
                        && row.operands[1].class == float64_class
                        && row.operands[0].fixed_view.is_none()
                        && row.operands[1].fixed_view.is_none()
                        && row.operands[0].tied_to.is_none()
                        && row.operands[1].tied_to.is_none()
                        && !row.operands[0].early_clobber
                        && !row.operands[1].early_clobber
                        && row.implicit_uses.is_empty()
                        && row.implicit_defs.is_empty()
                        && row.clobbers.is_empty()
                })
            })
        } else {
            None
        };
        if uses_float64 && copy_float64_key.is_none() {
            return None;
        }
        let max_live_gpr_shadows = match architecture {
            target::Architecture::X86_64 => MAX_LIVE_GPR_SHADOWS_X86_64,
            target::Architecture::Aarch64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64
            | target::Architecture::Alpha
            | target::Architecture::Riscv64 => MAX_LIVE_GPR_SHADOWS_AARCH64,
        };
        Some(Self {
            vec128_class,
            float64_class,
            binary_key,
            unary_key,
            compare_key,
            from_gpr32_kind,
            from_gpr32_key,
            to_gpr32_kind,
            to_gpr32_key,
            from_gpr64_kind,
            from_gpr64_key,
            to_gpr64_kind,
            to_gpr64_key,
            float64_to_vec128_key,
            vec128_to_float64_key,
            materialize_imm_key,
            compare_flags_key,
            copy_float64_key,
            max_live_gpr_shadows,
        })
    }
}

pub(crate) fn is_register_float_placement(placement: &ValuePlacement) -> bool {
    placement.shape.class == ValueClass::Float
        && matches!(
            placement.locations.as_slice(),
            [ValueLocation::Register {
                value_byte_offset: 0,
                byte_size,
                ..
            }] if *byte_size == placement.shape.byte_size && matches!(*byte_size, 4 | 8)
        )
}

pub(super) fn is_scalar_ieee_float(scalar_type: ClosedScalarType) -> bool {
    matches!(
        scalar_type,
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32 | IeeeFloatFormat::Binary64)
    )
}

pub(crate) fn encodable_float_constant(
    instruction: &LegalizedScalarInstruction,
    architecture: target::Architecture,
) -> Option<(IeeeFloatFormat, u64)> {
    let LegalizedScalarInstructionKind::Constant(semantic_vocabulary::IntegerValue::Unsigned(bits)) =
        instruction.kind
    else {
        return None;
    };
    let result = instruction.result?;
    let ClosedScalarType::IeeeFloat(format) = result.scalar_type else {
        return None;
    };
    let bits = u64::try_from(bits).ok()?;
    match architecture {
        target::Architecture::X86_64 => (bits == 0).then_some((format, 0)),
        target::Architecture::Aarch64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => {
            selected_instructions::instructions::aarch64_scalar_float_immediate_encoding(
                format, bits,
            )?;
            Some((format, bits))
        }
    }
}

pub(super) fn call_uses_value_only_as_register_float_arg(
    call: &LegalizedScalarCall,
    value: ValueId,
) -> bool {
    if call.target.selector() == Some(value) {
        return false;
    }
    if call
        .arguments
        .iter()
        .any(|arg| matches!(arg, LegalizedScalarArgument::Structural { .. }))
    {
        return false;
    }
    let mut saw_value = false;
    for arg in call.arguments.iter() {
        if let LegalizedScalarArgument::Scalar { placement, .. } = arg
            && arg.scalar_source() == Some(value)
        {
            if !is_register_float_placement(placement) {
                return false;
            }
            saw_value = true;
        }
    }
    saw_value
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SupportedFloatOp {
    Binary,
    Unary,
    Compare,
}

pub(super) fn classify_supported_float_op(
    instruction: &LegalizedScalarInstruction,
    target: target::NativeTarget,
) -> Option<SupportedFloatOp> {
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
        realization,
        arguments,
        ..
    } = &instruction.kind
    else {
        return None;
    };
    if !realization.supports_target(target) {
        return None;
    }
    let form = IeeeFloatArithmeticForm {
        operation: realization.operation,
        format: realization.format,
    };
    if arguments.len() != form.operand_count() {
        return None;
    }
    match realization.operation {
        FloatOp::Add
        | FloatOp::Subtract
        | FloatOp::Multiply
        | FloatOp::Divide
        | FloatOp::Minimum
        | FloatOp::Maximum => Some(SupportedFloatOp::Binary),
        FloatOp::SquareRoot | FloatOp::ConvertFormat => Some(SupportedFloatOp::Unary),
        FloatOp::Compare(
            Rel::Equal
            | Rel::NotEqual
            | Rel::Less
            | Rel::LessOrEqual
            | Rel::Greater
            | Rel::GreaterOrEqual,
        ) => Some(SupportedFloatOp::Compare),
        FloatOp::DirectedBinary { .. }
        | FloatOp::DirectedSquareRoot { .. }
        | FloatOp::DirectedFusedMultiplyAdd { .. }
        | FloatOp::Negate
        | FloatOp::FromInteger(_)
        | FloatOp::TruncateToInteger { .. }
        | FloatOp::MultiplyThenAdd
        | FloatOp::FusedMultiplyAdd
        | FloatOp::IsNan
        | FloatOp::IsInfinite
        | FloatOp::IsFinite
        | FloatOp::IsNormal
        | FloatOp::IsSubnormal
        | FloatOp::Classify => None,
    }
}

/// Instructions that cannot clobber allocatable vector/FP registers or break
/// straight-line per-block FP register residency.
pub(crate) fn is_float_vec_barrier(instruction: &LegalizedScalarInstruction) -> bool {
    !matches!(
        instruction.kind,
        LegalizedScalarInstructionKind::Constant(_)
            | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
            | LegalizedScalarInstructionKind::BooleanNot { .. }
            | LegalizedScalarInstructionKind::Compare { .. }
            | LegalizedScalarInstructionKind::IntegerWiden { .. }
            | LegalizedScalarInstructionKind::IntegerExactCast { .. }
            | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
            | LegalizedScalarInstructionKind::SaturatingBinary { .. }
            | LegalizedScalarInstructionKind::WrappingAdd { .. }
            | LegalizedScalarInstructionKind::WrappingSubtract { .. }
            | LegalizedScalarInstructionKind::WrappingMultiply { .. }
            | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
            | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
            | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
            | LegalizedScalarInstructionKind::ExactShiftRight { .. }
            | LegalizedScalarInstructionKind::ExactBinary { .. }
            | LegalizedScalarInstructionKind::BitwiseAnd { .. }
            | LegalizedScalarInstructionKind::BitwiseOr { .. }
            | LegalizedScalarInstructionKind::BitwiseXor { .. }
            | LegalizedScalarInstructionKind::BitwiseNot { .. }
            | LegalizedScalarInstructionKind::BitOp { .. }
    )
}

/// Per-function plan deciding which `NearestIeeeFloatArithmetic` operations,
/// direct float call results, and entry float parameters stay exclusively in
/// `VECTOR128` registers without a GPR shadow.
#[derive(Default)]
pub(crate) struct ScalarFloatPlan {
    pub(crate) keys: Option<NativeFloatRegKeys>,
    /// Sorted list of intra-block `ValueId`s defined by supported FP ops or
    /// direct float-register calls whose result stays solely in `VECTOR128`.
    vec_only_values: Vec<ValueId>,
    /// Sorted list of entry float-register parameter `ValueId`s that never cross
    /// a vector-clobbering barrier and are consumed solely in `VECTOR128`.
    entry_vec_only_values: Vec<ValueId>,
    /// Sorted list of `ValueId`s (block parameters, entry parameters, direct
    /// float-register call results, and cross-barrier FP results) kept in
    /// `FLOAT64` (`d0..d31`, callee-saved `d8..d15` across calls) instead of
    /// round-tripping through `GPR64`.
    float64_values: Vec<ValueId>,
}

impl ScalarFloatPlan {
    pub(crate) fn empty_with_keys(keys: Option<NativeFloatRegKeys>) -> Self {
        Self {
            keys,
            vec_only_values: Vec::new(),
            entry_vec_only_values: Vec::new(),
            float64_values: Vec::new(),
        }
    }

    pub(crate) fn analyze(
        source: &LegalizedScalarFunction,
        target: target::NativeTarget,
        keys: &SelectedConstraintKeys,
        catalog: &register_model::PreparedRegisterConstraintCatalog,
        required_values: &RequiredValues,
        pinned_values: &[ValueId],
        allow_entry_vec_params: bool,
    ) -> Self {
        let Some(reg_keys) = NativeFloatRegKeys::resolve(target.architecture, keys, catalog) else {
            return Self::default();
        };

        // Zero-allocation fast path for functions with no scalar IEEE-754 float values.
        let has_any_scalar_float = source
            .parameters
            .iter()
            .any(|param| is_scalar_ieee_float(param.scalar_type))
            || source.blocks.iter().any(|block| {
                block
                    .parameters
                    .iter()
                    .any(|param| is_scalar_ieee_float(param.scalar_type))
                    || block.instructions.iter().any(|instruction| {
                        instruction
                            .result
                            .is_some_and(|result| is_scalar_ieee_float(result.scalar_type))
                    })
            });
        if !has_any_scalar_float {
            return Self {
                keys: Some(reg_keys),
                vec_only_values: Vec::new(),
                entry_vec_only_values: Vec::new(),
                float64_values: Vec::new(),
            };
        }

        let returns_register_float = source
            .call_plan
            .result
            .as_ref()
            .is_some_and(is_register_float_placement);

        // 1. Collect intra-block candidates (supported FP ops + direct float-register calls)
        //    and per-block barrier segments.
        struct Candidate {
            value: ValueId,
            block_index: u32,
            def_index: u32,
            segment: u32,
            last_use_index: u32,
            escapes_to_gpr: bool,
        }

        const BLOCK_HAS_BARRIER: u8 = 1 << 0;
        const AFTER_BARRIER_AT_ENTRY: u8 = 1 << 1;
        const BARRIER_QUEUED: u8 = 1 << 2;

        let block_count = source.blocks.len();
        let total_instructions: usize = source
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        if block_count >= u32::MAX as usize || total_instructions >= u32::MAX as usize {
            return Self {
                keys: Some(reg_keys),
                vec_only_values: Vec::new(),
                entry_vec_only_values: Vec::new(),
                float64_values: Vec::new(),
            };
        }
        let mut candidates: Vec<Candidate> = Vec::new();
        let mut block_segment_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
        block_segment_offsets.push(0);
        // Flat per-instruction segment indices, allocated lazily only when a barrier occurs.
        let mut instruction_segments: Vec<u32> = Vec::new();
        let mut last_segments: Vec<u32> = Vec::with_capacity(block_count);
        let mut block_flags: Vec<u8> = Vec::with_capacity(block_count);
        let mut any_block_barrier = false;
        let mut flat_instruction_index = 0u32;

        for (block_index, block) in source.blocks.iter().enumerate() {
            let block_u32 = block_index as u32;
            let mut segment = 0u32;
            for (index, instruction) in block.instructions.iter().enumerate() {
                let inst_u32 = index as u32;
                if is_float_vec_barrier(instruction) {
                    segment += 1;
                    if instruction_segments.is_empty() {
                        instruction_segments.resize(total_instructions, 0);
                    }
                }
                if segment > 0 {
                    instruction_segments[flat_instruction_index as usize] = segment;
                }
                flat_instruction_index += 1;
                let is_fp_candidate = matches!(
                    classify_supported_float_op(instruction, target),
                    Some(SupportedFloatOp::Binary | SupportedFloatOp::Unary)
                );
                let is_call_candidate = matches!(
                    &instruction.kind,
                    LegalizedScalarInstructionKind::Call(call)
                        if call.structural_result.is_none()
                            && call
                                .result_placement
                                .as_ref()
                                .is_some_and(is_register_float_placement)
                );
                let is_const_candidate = reg_keys.materialize_imm_key.is_some()
                    && encodable_float_constant(instruction, target.architecture).is_some();
                if (is_fp_candidate || is_call_candidate || is_const_candidate)
                    && let Some(result) = instruction.result
                    && is_scalar_ieee_float(result.scalar_type)
                {
                    candidates.push(Candidate {
                        value: result.value,
                        block_index: block_u32,
                        def_index: inst_u32,
                        segment,
                        last_use_index: inst_u32,
                        escapes_to_gpr: false,
                    });
                }
            }
            let term_barrier = matches!(
                block.terminator,
                LegalizedScalarTerminator::ReturnCleanup { .. }
                    | LegalizedScalarTerminator::InvokeNoNormal { .. }
            ) || block.terminator.cleanup_calls().next().is_some();
            let has_barrier = segment > 0 || term_barrier;
            any_block_barrier |= has_barrier;
            block_flags.push(if has_barrier { BLOCK_HAS_BARRIER } else { 0 });
            last_segments.push(segment);
            block_segment_offsets.push(flat_instruction_index);
        }

        // 2. Collect candidate entry float-register parameters (when allowed).
        struct EntryCandidate {
            value: ValueId,
            escapes_to_gpr: bool,
        }
        let mut entry_candidates: Vec<EntryCandidate> = Vec::new();
        if allow_entry_vec_params {
            for parameter in &source.parameters {
                if required_values.contains(&parameter.value)
                    && is_scalar_ieee_float(parameter.scalar_type)
                    && is_register_float_placement(&parameter.placement)
                {
                    entry_candidates.push(EntryCandidate {
                        value: parameter.value,
                        escapes_to_gpr: false,
                    });
                }
            }
        }

        // On x86-64, System V calls clobber every XMM register, so keeping
        // cross-block floats in XMM across them would force stack spills or
        // leave no candidate view instead of keeping them in callee-saved GPRs.
        let allow_float64_residency = reg_keys.copy_float64_key.is_some()
            && !(target.architecture == target::Architecture::X86_64
                && function_clobbers_all_xmm(source, target));

        if candidates.is_empty() && entry_candidates.is_empty() {
            let float64_values = if allow_float64_residency {
                analyze_float64_values(
                    source,
                    target,
                    required_values,
                    pinned_values,
                    allow_entry_vec_params,
                    returns_register_float,
                    &[],
                    &[],
                )
            } else {
                Vec::new()
            };
            return Self {
                keys: Some(reg_keys),
                vec_only_values: Vec::new(),
                entry_vec_only_values: Vec::new(),
                float64_values,
            };
        }
        if !candidates.is_sorted_by_key(|candidate| candidate.value) {
            candidates.sort_unstable_by_key(|candidate| candidate.value);
        }
        if !entry_candidates.is_sorted_by_key(|candidate| candidate.value) {
            entry_candidates.sort_unstable_by_key(|candidate| candidate.value);
        }

        // 3. Propagate whether any path from function entry to each block's entry
        //    crosses a vector-clobbering barrier in O(B + E) using a worklist.
        if !entry_candidates.is_empty() && any_block_barrier {
            let mut worklist: Vec<u32> = Vec::with_capacity(block_count);
            for (block_index, flags) in block_flags.iter_mut().enumerate() {
                if (*flags & BLOCK_HAS_BARRIER) != 0 {
                    *flags |= BARRIER_QUEUED;
                    worklist.push(block_index as u32);
                }
            }
            let mut head_index = 0usize;
            while head_index < worklist.len() {
                let block_index = worklist[head_index] as usize;
                head_index += 1;
                let mut mark_target = |target_id: BlockId| {
                    if let Some(target_block_index) = source.block_index(target_id) {
                        block_flags[target_block_index] |= AFTER_BARRIER_AT_ENTRY;
                        if (block_flags[target_block_index] & BARRIER_QUEUED) == 0 {
                            block_flags[target_block_index] |= BARRIER_QUEUED;
                            worklist.push(target_block_index as u32);
                        }
                    }
                };
                match &source.blocks[block_index].terminator {
                    LegalizedScalarTerminator::Jump { successor, .. } => {
                        mark_target(successor.target);
                    }
                    LegalizedScalarTerminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        mark_target(when_true.target);
                        mark_target(when_false.target);
                    }
                    LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                        for case in cases.iter() {
                            mark_target(case.target);
                        }
                    }
                    LegalizedScalarTerminator::EliminateEmpty { .. }
                    | LegalizedScalarTerminator::InvokeNoNormal { .. }
                    | LegalizedScalarTerminator::ExternalCompletion { .. }
                    | LegalizedScalarTerminator::Crash { .. }
                    | LegalizedScalarTerminator::PrivilegeExit { .. }
                    | LegalizedScalarTerminator::Return(_)
                    | LegalizedScalarTerminator::ReturnCleanup { .. } => {}
                }
            }
        }

        // 4. Mark pinned values as escaping to GPR.
        for value in pinned_values {
            if let Ok(slot) = candidates.binary_search_by_key(value, |candidate| candidate.value) {
                candidates[slot].escapes_to_gpr = true;
            }
            if let Ok(slot) =
                entry_candidates.binary_search_by_key(value, |candidate| candidate.value)
            {
                entry_candidates[slot].escapes_to_gpr = true;
            }
        }

        // 5. Scan every live instruction and terminator use.
        let has_instruction_barriers = !instruction_segments.is_empty();
        for (block_index, block) in source.blocks.iter().enumerate() {
            let block_u32 = block_index as u32;
            let block_seg_base = block_segment_offsets[block_index] as usize;
            let after_entry_barrier = (block_flags[block_index] & AFTER_BARRIER_AT_ENTRY) != 0;
            for (index, instruction) in block.instructions.iter().enumerate() {
                if is_dead_elidable_scalar(instruction, required_values) {
                    continue;
                }
                let inst_u32 = index as u32;
                let is_supported_fp_consumer =
                    classify_supported_float_op(instruction, target).is_some();
                let seg = if has_instruction_barriers {
                    instruction_segments[block_seg_base + index]
                } else {
                    0
                };
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                let call_ref = match &instruction.kind {
                    LegalizedScalarInstructionKind::Call(call) => Some(call),
                    _ => None,
                };
                instruction.visit_scalar_operands(|value| {
                    if let Ok(slot) =
                        candidates.binary_search_by_key(&value, |candidate| candidate.value)
                    {
                        let candidate = &mut candidates[slot];
                        let valid_fp_use = is_supported_fp_consumer
                            && candidate.block_index == block_u32
                            && candidate.segment == seg
                            && inst_u32 > candidate.def_index;
                        let valid_call_arg_use = call_ref.is_some_and(|call| {
                            candidate.block_index == block_u32
                                && seg == candidate.segment + 1
                                && inst_u32 > candidate.def_index
                                && call_uses_value_only_as_register_float_arg(call, value)
                        });
                        if !valid_fp_use && !valid_call_arg_use {
                            candidate.escapes_to_gpr = true;
                        } else if inst_u32 > candidate.last_use_index {
                            candidate.last_use_index = inst_u32;
                        }
                    }
                    if let Ok(slot) =
                        entry_candidates.binary_search_by_key(&value, |candidate| candidate.value)
                    {
                        let candidate = &mut entry_candidates[slot];
                        let valid_fp_use =
                            !after_entry_barrier && seg == 0 && is_supported_fp_consumer;
                        let valid_call_arg_use = call_ref.is_some_and(|call| {
                            !after_entry_barrier
                                && seg == 1
                                && call_uses_value_only_as_register_float_arg(call, value)
                        });
                        if !valid_fp_use && !valid_call_arg_use {
                            candidate.escapes_to_gpr = true;
                        }
                    }
                });
            }
            let return_float_value = match &block.terminator {
                LegalizedScalarTerminator::Return(returned) if returns_register_float => {
                    match returned.value {
                        legalized_operations::LegalizedScalarReturnValue::Value {
                            value,
                            scalar_type,
                        } if is_scalar_ieee_float(scalar_type) => Some(value),
                        legalized_operations::LegalizedScalarReturnValue::Unit
                        | legalized_operations::LegalizedScalarReturnValue::SharedDescriptor {
                            ..
                        }
                        | legalized_operations::LegalizedScalarReturnValue::StructuralParameter {
                            ..
                        }
                        | legalized_operations::LegalizedScalarReturnValue::Structural { .. }
                        | legalized_operations::LegalizedScalarReturnValue::Value { .. } => None,
                    }
                }
                LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::InvokeNoNormal { .. }
                | LegalizedScalarTerminator::ExternalCompletion { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit { .. }
                | LegalizedScalarTerminator::StructuralCase { .. }
                | LegalizedScalarTerminator::Return(_)
                | LegalizedScalarTerminator::ReturnCleanup { .. }
                | LegalizedScalarTerminator::Jump { .. }
                | LegalizedScalarTerminator::Conditional { .. } => None,
            };
            let last_seg = last_segments[block_index];
            let block_len = block.instructions.len();
            visit_terminator_live_values(&block.terminator, required_values, |value| {
                if let Ok(slot) =
                    candidates.binary_search_by_key(&value, |candidate| candidate.value)
                {
                    let candidate = &mut candidates[slot];
                    let valid_return = return_float_value == Some(value)
                        && candidate.block_index == block_u32
                        && candidate.segment == last_seg;
                    if valid_return {
                        if block_len > 0 {
                            candidate.last_use_index = (block_len - 1) as u32;
                        }
                    } else {
                        candidate.escapes_to_gpr = true;
                    }
                }
                if let Ok(slot) =
                    entry_candidates.binary_search_by_key(&value, |candidate| candidate.value)
                {
                    let valid_return =
                        return_float_value == Some(value) && !after_entry_barrier && last_seg == 0;
                    if !valid_return {
                        entry_candidates[slot].escapes_to_gpr = true;
                    }
                }
            });
        }

        let mut entry_vec_only_values: Vec<ValueId> = entry_candidates
            .into_iter()
            .filter(|candidate| !candidate.escapes_to_gpr)
            .take(MAX_ENTRY_VEC_PARAMS)
            .map(|candidate| candidate.value)
            .collect();
        if !entry_vec_only_values.is_sorted() {
            entry_vec_only_values.sort_unstable();
        }

        // 6. Enforce simultaneous live pure-FP cap per block (accounting for
        //    function-wide entry vector parameters) so register pressure stays
        //    well within the target's allocatable vector/FP registers.
        let max_pure_vec_live = match target.architecture {
            target::Architecture::X86_64 => MAX_PURE_VEC_LIVE_X86_64,
            target::Architecture::Aarch64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64
            | target::Architecture::Alpha
            | target::Architecture::Riscv64 => MAX_PURE_VEC_LIVE_AARCH64,
        };
        let intra_block_cap = max_pure_vec_live.saturating_sub(entry_vec_only_values.len());
        let intra_block_cap_u8 = u8::try_from(intra_block_cap).unwrap_or(u8::MAX);
        let mut vec_only_values = Vec::new();
        if intra_block_cap_u8 > 0 {
            let mut eligible_by_block: Vec<(u32, u32, u32)> = candidates
                .iter()
                .enumerate()
                .filter(|(_, candidate)| !candidate.escapes_to_gpr)
                .map(|(slot, candidate)| (candidate.block_index, candidate.def_index, slot as u32))
                .collect();
            if !eligible_by_block.is_empty() {
                if !eligible_by_block
                    .is_sorted_by_key(|&(block_index, def_index, _)| (block_index, def_index))
                {
                    eligible_by_block.sort_unstable_by_key(|&(block_index, def_index, _)| {
                        (block_index, def_index)
                    });
                }
                let mut pressure: Vec<u8> = Vec::new();
                let mut run_start = 0usize;
                while run_start < eligible_by_block.len() {
                    let block_u32 = eligible_by_block[run_start].0;
                    let mut run_end = run_start + 1;
                    while run_end < eligible_by_block.len()
                        && eligible_by_block[run_end].0 == block_u32
                    {
                        run_end += 1;
                    }
                    let block_len = source.blocks[block_u32 as usize].instructions.len();
                    if run_end - run_start <= intra_block_cap {
                        for &(_, _, slot) in &eligible_by_block[run_start..run_end] {
                            vec_only_values.push(candidates[slot as usize].value);
                        }
                    } else {
                        pressure.clear();
                        pressure.resize(block_len, 0);
                        for &(_, _, slot) in &eligible_by_block[run_start..run_end] {
                            let candidate = &candidates[slot as usize];
                            let start = candidate.def_index as usize;
                            let end = candidate.last_use_index as usize;
                            let fits = pressure[start..=end]
                                .iter()
                                .all(|&count| count < intra_block_cap_u8);
                            if fits {
                                for count in &mut pressure[start..=end] {
                                    *count += 1;
                                }
                                vec_only_values.push(candidate.value);
                            }
                        }
                    }
                    run_start = run_end;
                }
                if !vec_only_values.is_sorted() {
                    vec_only_values.sort_unstable();
                }
            }
        }
        let float64_values = if allow_float64_residency {
            analyze_float64_values(
                source,
                target,
                required_values,
                pinned_values,
                allow_entry_vec_params,
                returns_register_float,
                &vec_only_values,
                &entry_vec_only_values,
            )
        } else {
            Vec::new()
        };
        Self {
            keys: Some(reg_keys),
            vec_only_values,
            entry_vec_only_values,
            float64_values,
        }
    }

    #[inline]
    pub(crate) fn is_vec_only(&self, value: ValueId) -> bool {
        self.vec_only_values.binary_search(&value).is_ok()
    }

    #[inline]
    pub(crate) fn is_entry_vec_only(&self, value: ValueId) -> bool {
        self.entry_vec_only_values.binary_search(&value).is_ok()
    }

    #[inline]
    pub(crate) fn is_float64(&self, value: ValueId) -> bool {
        self.float64_values.binary_search(&value).is_ok()
    }
}

struct LiveFloatRegister {
    value: ValueId,
    register: VirtualRegisterId,
    definition_site: ValueDefinitionSite,
    scalar_type: ClosedScalarType,
    vec_only: bool,
}

#[derive(Default)]
pub(crate) struct LiveFloatRegisters {
    /// Entry float-register parameters kept in `VECTOR128` across barrier-free
    /// blocks, sorted by `value`. Never mutated after function entry.
    entry_entries: Vec<LiveFloatRegister>,
    /// Per-segment live `VECTOR128` values (cleared on block start and barriers).
    entries: Vec<LiveFloatRegister>,
    /// Number of non-`vec_only` GPR-shadowed entries currently in `entries`.
    shadow_count: usize,
    /// Set to `true` after a vector-clobbering barrier in the current block;
    /// reset to `false` at each block start. Prevents accidental lookup of
    /// `entry_entries` after a barrier within the same block.
    entry_clobbered_in_block: bool,
}

impl LiveFloatRegisters {
    pub(crate) fn begin_block(&mut self) {
        self.entries.clear();
        self.shadow_count = 0;
        self.entry_clobbered_in_block = false;
    }

    pub(crate) fn on_barrier(&mut self) {
        self.entries.clear();
        self.shadow_count = 0;
        self.entry_clobbered_in_block = true;
    }

    pub(crate) fn insert_entry(
        &mut self,
        value: ValueId,
        register: VirtualRegisterId,
        definition_site: ValueDefinitionSite,
        scalar_type: ClosedScalarType,
    ) {
        let entry = LiveFloatRegister {
            value,
            register,
            definition_site,
            scalar_type,
            vec_only: true,
        };
        self.entry_entries.push(entry);
        let last = self.entry_entries.len() - 1;
        if last > 0 && self.entry_entries[last - 1].value > value {
            let position =
                self.entry_entries[..last].partition_point(|existing| existing.value <= value);
            self.entry_entries[position..].rotate_right(1);
        }
    }

    fn lookup(&self, value: ValueId) -> Option<(VirtualRegisterId, ClosedScalarType)> {
        self.lookup_with_site(value)
            .map(|(register, _, scalar_type)| (register, scalar_type))
    }

    pub(crate) fn lookup_with_site(
        &self,
        value: ValueId,
    ) -> Option<(VirtualRegisterId, ValueDefinitionSite, ClosedScalarType)> {
        if let Some(entry) = self.entries.iter().find(|entry| entry.value == value) {
            return Some((entry.register, entry.definition_site, entry.scalar_type));
        }
        if !self.entry_clobbered_in_block {
            let start_index = self
                .entry_entries
                .partition_point(|entry| entry.value < value);
            if let Some(entry) = self
                .entry_entries
                .get(start_index)
                .filter(|entry| entry.value == value)
            {
                return Some((entry.register, entry.definition_site, entry.scalar_type));
            }
        }
        None
    }

    pub(crate) fn insert(
        &mut self,
        value: ValueId,
        register: VirtualRegisterId,
        definition_site: ValueDefinitionSite,
        scalar_type: ClosedScalarType,
        vec_only: bool,
    ) {
        self.insert_with_shadow_cap(
            value,
            register,
            definition_site,
            scalar_type,
            vec_only,
            MAX_LIVE_GPR_SHADOWS_AARCH64,
        );
    }

    fn insert_with_shadow_cap(
        &mut self,
        value: ValueId,
        register: VirtualRegisterId,
        definition_site: ValueDefinitionSite,
        scalar_type: ClosedScalarType,
        vec_only: bool,
        max_shadows: usize,
    ) {
        if !vec_only {
            if self.shadow_count >= max_shadows
                && let Some(evict) = self.entries.iter().position(|entry| !entry.vec_only)
            {
                self.entries.remove(evict);
                self.shadow_count -= 1;
            }
            self.shadow_count += 1;
        }
        self.entries.push(LiveFloatRegister {
            value,
            register,
            definition_site,
            scalar_type,
            vec_only,
        });
    }
}

#[test]
fn shadow_pressure_only_evicts_recoverable_copies() {
    let scalar_type = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let value = |index| ValueId::new(index).unwrap();
    for limit in [MAX_LIVE_GPR_SHADOWS_X86_64, MAX_LIVE_GPR_SHADOWS_AARCH64] {
        let mut live = LiveFloatRegisters::default();
        let site = ValueDefinitionSite::FunctionParameter(0);
        live.insert_entry(value(100), VirtualRegisterId(100), site, scalar_type);
        live.insert(value(101), VirtualRegisterId(101), site, scalar_type, true);
        for index in 1..=limit + 1 {
            live.insert_with_shadow_cap(
                value(index as u64),
                VirtualRegisterId(index as u32),
                site,
                scalar_type,
                false,
                limit,
            );
        }
        assert_eq!(live.lookup(value(1)), None);
        assert_eq!(
            live.lookup(value(2)),
            Some((VirtualRegisterId(2), scalar_type))
        );
        assert!(live.lookup(value(101)).is_some());
        assert!(live.lookup(value(100)).is_some());
        live.on_barrier();
        assert!(live.lookup(value(2)).is_none());
        assert!(live.lookup(value(101)).is_none());
        assert!(live.lookup(value(100)).is_none());
        live.begin_block();
        assert!(live.lookup(value(100)).is_some());
    }
}

mod emission;
mod float64_analysis;
#[cfg(test)]
mod tests;

pub(crate) use emission::{
    emit, emit_branch_compare, fusable_branch_compare, try_emit_immediate_constant,
};
#[cfg(test)]
use float64_analysis::propagate_float64_fp_uses_csr;
use float64_analysis::{
    analyze_float64_values, function_clobbers_all_xmm, visit_terminator_live_values,
};
