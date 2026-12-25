// Native IEEE-754 float register residency planning (`VECTOR128` / `FLOAT64`) and instruction selection.

use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    obligation_provenance, operation_provenance,
};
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
    SelectedInstructionId, VirtualRegister, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, ClosedScalarType, IeeeFloatComparisonOperation as Rel, IeeeFloatFormat, ValueId,
};

// Non-escaping IEEE-754 floats stay in float/vector SSA registers by type;
// register allocation handles spilling only under genuine register pressure.
const MAX_PURE_VEC_LIVE_AARCH64: usize = usize::MAX;
const MAX_PURE_VEC_LIVE_X86_64: usize = usize::MAX;
const MAX_ENTRY_VEC_PARAMS: usize = usize::MAX;
const MAX_LIVE_GPR_SHADOWS_AARCH64: usize = 12;
const MAX_LIVE_GPR_SHADOWS_X86_64: usize = 8;
const MAX_FLOAT64_BLOCK_PARAMS_AARCH64: usize = usize::MAX;
const MAX_FLOAT64_INTRA_BLOCK_AARCH64: usize = usize::MAX;
const MAX_FLOAT64_ENTRY_PARAMS_AARCH64: usize = usize::MAX;
const MAX_FLOAT64_BLOCK_PARAMS_WIN64: usize = usize::MAX;
const MAX_FLOAT64_INTRA_BLOCK_WIN64: usize = usize::MAX;
const MAX_FLOAT64_ENTRY_PARAMS_WIN64: usize = usize::MAX;
const MAX_FLOAT64_BLOCK_PARAMS_X86_64: usize = usize::MAX;
const MAX_FLOAT64_INTRA_BLOCK_X86_64: usize = usize::MAX;
const MAX_FLOAT64_ENTRY_PARAMS_X86_64: usize = usize::MAX;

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

    fn resolve(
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

fn is_scalar_ieee_float(scalar_type: ClosedScalarType) -> bool {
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

fn call_uses_value_only_as_register_float_arg(call: &LegalizedScalarCall, value: ValueId) -> bool {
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
    for arg in &call.arguments {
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
enum SupportedFloatOp {
    Binary,
    Unary,
    Compare,
}

fn classify_supported_float_op(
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
                        for case in cases {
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

fn function_clobbers_all_xmm(
    source: &LegalizedScalarFunction,
    target: target::NativeTarget,
) -> bool {
    let win64 = target.object_format == target::ObjectFormat::Coff;
    source.blocks.iter().any(|block| {
        block.terminator.cleanup_calls().next().is_some()
            || matches!(
                block.terminator,
                LegalizedScalarTerminator::InvokeNoNormal { .. }
                    | LegalizedScalarTerminator::ExternalCompletion { .. }
            )
            || block.instructions.iter().any(|instruction| {
                matches!(
                    &instruction.kind,
                    LegalizedScalarInstructionKind::Call(call)
                        if !win64
                            || call.call_plan.policy
                                != calling_conventions::CallingPolicy::MicrosoftX64
                ) || matches!(
                    instruction.kind,
                    LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                        if !win64
                ) || matches!(
                    instruction.kind,
                    LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                        | LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                        | LegalizedScalarInstructionKind::RegisterAccess { .. }
                )
            })
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Float64Origin {
    BlockParam { block_index: u32 },
    EntryParam,
    IntraBlock { block_index: u32, def_index: u32 },
}

fn analyze_float64_values(
    source: &LegalizedScalarFunction,
    target: target::NativeTarget,
    required_values: &RequiredValues,
    pinned_values: &[ValueId],
    allow_entry_params: bool,
    returns_register_float: bool,
    vec_only_values: &[ValueId],
    entry_vec_only_values: &[ValueId],
) -> Vec<ValueId> {
    struct Float64Candidate {
        value: ValueId,
        origin: Float64Origin,
        last_use_index: u32,
        used_in_other_block: bool,
        has_fp_use: bool,
        unsupported: bool,
    }

    if source.blocks.len() >= u32::MAX as usize {
        return Vec::new();
    }

    let mut candidates: Vec<Float64Candidate> = Vec::new();
    if allow_entry_params {
        for parameter in &source.parameters {
            if required_values.contains(&parameter.value)
                && is_scalar_ieee_float(parameter.scalar_type)
                && is_register_float_placement(&parameter.placement)
                && entry_vec_only_values
                    .binary_search(&parameter.value)
                    .is_err()
            {
                candidates.push(Float64Candidate {
                    value: parameter.value,
                    origin: Float64Origin::EntryParam,
                    last_use_index: 0,
                    used_in_other_block: false,
                    has_fp_use: false,
                    unsupported: false,
                });
            }
        }
    }
    for (block_index, block) in source.blocks.iter().enumerate() {
        let block_u32 = block_index as u32;
        if block.instructions.len() >= u32::MAX as usize {
            return Vec::new();
        }
        for parameter in &block.parameters {
            if required_values.contains(&parameter.value)
                && is_scalar_ieee_float(parameter.scalar_type)
            {
                candidates.push(Float64Candidate {
                    value: parameter.value,
                    origin: Float64Origin::BlockParam {
                        block_index: block_u32,
                    },
                    last_use_index: 0,
                    used_in_other_block: false,
                    has_fp_use: false,
                    unsupported: false,
                });
            }
        }
        for (def_index, instruction) in block.instructions.iter().enumerate() {
            let def_u32 = def_index as u32;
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
            if (is_fp_candidate || is_call_candidate)
                && let Some(result) = instruction.result
                && required_values.contains(&result.value)
                && is_scalar_ieee_float(result.scalar_type)
                && vec_only_values.binary_search(&result.value).is_err()
            {
                candidates.push(Float64Candidate {
                    value: result.value,
                    origin: Float64Origin::IntraBlock {
                        block_index: block_u32,
                        def_index: def_u32,
                    },
                    last_use_index: def_u32,
                    used_in_other_block: false,
                    has_fp_use: false,
                    unsupported: false,
                });
            }
        }
    }
    if candidates.is_empty() || candidates.len() >= u32::MAX as usize {
        return Vec::new();
    }
    if !candidates.is_sorted_by_key(|candidate| candidate.value) {
        candidates.sort_unstable_by_key(|candidate| candidate.value);
    }

    for value in pinned_values {
        if let Ok(slot) = candidates.binary_search_by_key(value, |candidate| candidate.value) {
            candidates[slot].unsupported = true;
        }
    }

    let mut binding_edges: Vec<(usize, usize)> = Vec::new();
    for (block_index, block) in source.blocks.iter().enumerate() {
        let block_u32 = block_index as u32;
        let block_len = block.instructions.len();
        for (index, instruction) in block.instructions.iter().enumerate() {
            if is_dead_elidable_scalar(instruction, required_values) {
                continue;
            }
            let inst_u32 = index as u32;
            let is_supported_fp = classify_supported_float_op(instruction, target).is_some();
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let call_ref = match &instruction.kind {
                LegalizedScalarInstructionKind::Call(call) => Some(call),
                _ => None,
            };
            let is_supported_gpr_store = matches!(
                instruction.kind,
                LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
            );
            instruction.visit_scalar_operands(|value| {
                let Ok(slot) = candidates.binary_search_by_key(&value, |candidate| candidate.value)
                else {
                    return;
                };
                let candidate = &mut candidates[slot];
                let valid_fp_use = is_supported_fp
                    || call_ref.is_some_and(|call| {
                        call_uses_value_only_as_register_float_arg(call, value)
                    });
                if valid_fp_use {
                    candidate.has_fp_use = true;
                } else if !is_supported_gpr_store {
                    candidate.unsupported = true;
                }
                if let Float64Origin::IntraBlock {
                    block_index: def_block,
                    ..
                } = candidate.origin
                {
                    if def_block == block_u32 {
                        if inst_u32 > candidate.last_use_index {
                            candidate.last_use_index = inst_u32;
                        }
                    } else {
                        candidate.used_in_other_block = true;
                    }
                }
            });
        }

        let mark_unsupported = |candidates: &mut [Float64Candidate], value: ValueId| {
            if let Ok(slot) = candidates.binary_search_by_key(&value, |candidate| candidate.value) {
                candidates[slot].unsupported = true;
            }
        };
        let mut handle_successor =
            |successor: &legalized_operations::LegalizedScalarSuccessor,
             candidates: &mut [Float64Candidate]| {
                for (_, call) in &successor.cleanup_calls {
                    super::integer_arithmetic::visit_call_values(call, &mut |value| {
                        mark_unsupported(candidates, value);
                    });
                }
                for binding in &successor.structural_bindings {
                    super::integer_arithmetic::visit_path_runtime_indices(
                        &binding.semantic.argument.path,
                        &mut |value| mark_unsupported(candidates, value),
                    );
                    for index in &binding.indices {
                        mark_unsupported(candidates, index.operand.value);
                    }
                }
                for binding in &successor.bindings {
                    if !required_values.contains(&binding.parameter) {
                        continue;
                    }
                    let Ok(arg_slot) = candidates
                        .binary_search_by_key(&binding.argument, |candidate| candidate.value)
                    else {
                        continue;
                    };
                    if let Float64Origin::IntraBlock {
                        block_index: def_block,
                        ..
                    } = candidates[arg_slot].origin
                    {
                        if def_block == block_u32 {
                            if block_len > 0 {
                                candidates[arg_slot].last_use_index = (block_len - 1) as u32;
                            }
                        } else {
                            candidates[arg_slot].used_in_other_block = true;
                        }
                    }
                    if let Ok(param_slot) = candidates
                        .binary_search_by_key(&binding.parameter, |candidate| candidate.value)
                    {
                        binding_edges.push((arg_slot, param_slot));
                    }
                }
            };
        match &block.terminator {
            LegalizedScalarTerminator::Return(returned) if returns_register_float => {
                if let legalized_operations::LegalizedScalarReturnValue::Value {
                    value,
                    scalar_type,
                } = returned.value
                    && is_scalar_ieee_float(scalar_type)
                    && let Ok(slot) =
                        candidates.binary_search_by_key(&value, |candidate| candidate.value)
                {
                    candidates[slot].has_fp_use = true;
                    if let Float64Origin::IntraBlock {
                        block_index: def_block,
                        ..
                    } = candidates[slot].origin
                    {
                        if def_block == block_u32 {
                            if block_len > 0 {
                                candidates[slot].last_use_index = (block_len - 1) as u32;
                            }
                        } else {
                            candidates[slot].used_in_other_block = true;
                        }
                    }
                } else {
                    visit_terminator_live_values(&block.terminator, required_values, |value| {
                        mark_unsupported(&mut candidates, value);
                    });
                }
            }
            LegalizedScalarTerminator::Jump { successor, .. } => {
                handle_successor(successor, &mut candidates);
            }
            LegalizedScalarTerminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                mark_unsupported(&mut candidates, *condition);
                handle_successor(when_true, &mut candidates);
                handle_successor(when_false, &mut candidates);
            }
            LegalizedScalarTerminator::EliminateEmpty { .. }
            | LegalizedScalarTerminator::InvokeNoNormal { .. }
            | LegalizedScalarTerminator::ExternalCompletion { .. }
            | LegalizedScalarTerminator::Crash { .. }
            | LegalizedScalarTerminator::PrivilegeExit { .. }
            | LegalizedScalarTerminator::StructuralCase { .. }
            | LegalizedScalarTerminator::Return(_)
            | LegalizedScalarTerminator::ReturnCleanup { .. } => {
                visit_terminator_live_values(&block.terminator, required_values, |value| {
                    mark_unsupported(&mut candidates, value);
                });
            }
        }
    }

    // Propagate FP-native usage backward across block-parameter bindings in
    // O(C + E) via flat CSR reverse adjacency + worklist BFS so call results or
    // computed floats feeding FP-resident loop parameters stay in `FLOAT64`
    // across the backedge.
    if !binding_edges.is_empty()
        && candidates
            .iter()
            .any(|candidate| !candidate.unsupported && candidate.has_fp_use)
    {
        propagate_float64_fp_uses_csr(
            &binding_edges,
            &mut candidates,
            |candidate| candidate.unsupported,
            |candidate| candidate.has_fp_use,
            |candidate| candidate.has_fp_use = true,
        );
    }

    let (max_block_params, max_intra_block, max_entry_params) = match target.architecture {
        target::Architecture::X86_64 if target.object_format == target::ObjectFormat::Coff => (
            MAX_FLOAT64_BLOCK_PARAMS_WIN64,
            MAX_FLOAT64_INTRA_BLOCK_WIN64,
            MAX_FLOAT64_ENTRY_PARAMS_WIN64,
        ),
        target::Architecture::X86_64 => (
            MAX_FLOAT64_BLOCK_PARAMS_X86_64,
            MAX_FLOAT64_INTRA_BLOCK_X86_64,
            MAX_FLOAT64_ENTRY_PARAMS_X86_64,
        ),
        target::Architecture::Aarch64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => (
            MAX_FLOAT64_BLOCK_PARAMS_AARCH64,
            MAX_FLOAT64_INTRA_BLOCK_AARCH64,
            MAX_FLOAT64_ENTRY_PARAMS_AARCH64,
        ),
    };
    let max_block_params_u8 = u8::try_from(max_block_params).unwrap_or(u8::MAX);
    let max_intra_block_u8 = u8::try_from(max_intra_block).unwrap_or(u8::MAX);
    let mut selected = Vec::new();
    let mut block_param_counts: Vec<u8> = Vec::new();
    let mut entry_count = 0usize;
    let mut intra_by_block: Vec<(u32, u32, u32)> = Vec::new();

    for (slot, candidate) in candidates.iter().enumerate() {
        if candidate.unsupported || !candidate.has_fp_use {
            continue;
        }
        match candidate.origin {
            Float64Origin::BlockParam { block_index } => {
                if block_param_counts.is_empty() {
                    block_param_counts.resize(source.blocks.len(), 0);
                }
                let block_idx = block_index as usize;
                if block_param_counts[block_idx] < max_block_params_u8 {
                    block_param_counts[block_idx] += 1;
                    selected.push(candidate.value);
                }
            }
            Float64Origin::EntryParam => {
                if entry_count < max_entry_params {
                    entry_count += 1;
                    selected.push(candidate.value);
                }
            }
            Float64Origin::IntraBlock {
                block_index,
                def_index,
            } => {
                if !candidate.used_in_other_block {
                    intra_by_block.push((block_index, def_index, slot as u32));
                }
            }
        }
    }

    if !intra_by_block.is_empty() {
        if !intra_by_block.is_sorted_by_key(|&(block_index, def_index, _)| (block_index, def_index))
        {
            intra_by_block
                .sort_unstable_by_key(|&(block_index, def_index, _)| (block_index, def_index));
        }
        let mut pressure: Vec<u8> = Vec::new();
        let mut run_start = 0usize;
        while run_start < intra_by_block.len() {
            let block_u32 = intra_by_block[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < intra_by_block.len() && intra_by_block[run_end].0 == block_u32 {
                run_end += 1;
            }
            let block_len = source.blocks[block_u32 as usize].instructions.len();
            if run_end - run_start <= max_intra_block {
                for &(_, def_u32, slot) in &intra_by_block[run_start..run_end] {
                    let candidate = &candidates[slot as usize];
                    let def_index = def_u32 as usize;
                    let end = (candidate.last_use_index as usize).min(block_len.saturating_sub(1));
                    if def_index <= end {
                        selected.push(candidate.value);
                    }
                }
            } else {
                pressure.clear();
                pressure.resize(block_len, 0);
                for &(_, def_u32, slot) in &intra_by_block[run_start..run_end] {
                    let candidate = &candidates[slot as usize];
                    let def_index = def_u32 as usize;
                    let end = (candidate.last_use_index as usize).min(block_len.saturating_sub(1));
                    if def_index <= end
                        && pressure[def_index..=end]
                            .iter()
                            .all(|&count| count < max_intra_block_u8)
                    {
                        for count in &mut pressure[def_index..=end] {
                            *count += 1;
                        }
                        selected.push(candidate.value);
                    }
                }
            }
            run_start = run_end;
        }
    }

    if !selected.is_sorted() {
        selected.sort_unstable();
    }
    selected
}

fn visit_terminator_live_values(
    terminator: &LegalizedScalarTerminator,
    required_values: &RequiredValues,
    mut visit: impl FnMut(ValueId),
) {
    for (_, call) in terminator.cleanup_calls() {
        super::integer_arithmetic::visit_call_values(call, &mut visit);
    }
    fn visit_successor(
        successor: &legalized_operations::LegalizedScalarSuccessor,
        required_values: &RequiredValues,
        mut visit: impl FnMut(ValueId),
    ) {
        for binding in &successor.bindings {
            if required_values.contains(&binding.parameter) {
                visit(binding.argument);
            }
        }
        for binding in &successor.structural_bindings {
            for segment in &binding.semantic.argument.path {
                if let Some((index, _)) = segment.runtime_index() {
                    visit(index);
                }
            }
            for index in &binding.indices {
                visit(index.operand.value);
            }
        }
    }
    match terminator {
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
            super::integer_arithmetic::visit_call_values(call, &mut visit);
        }
        LegalizedScalarTerminator::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments {
                visit(argument.source.source_value());
            }
            for argument in structural_arguments {
                super::integer_arithmetic::visit_path_runtime_indices(&argument.path, &mut visit);
            }
        }
        LegalizedScalarTerminator::Return(returned)
        | LegalizedScalarTerminator::ReturnCleanup { returned, .. } => {
            if let legalized_operations::LegalizedScalarReturnValue::Value { value, .. } =
                returned.value
            {
                visit(value);
            }
        }
        LegalizedScalarTerminator::Jump { successor, .. } => {
            visit_successor(successor, required_values, &mut visit)
        }
        LegalizedScalarTerminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            visit(*condition);
            visit_successor(when_true, required_values, &mut visit);
            visit_successor(when_false, required_values, &mut visit);
        }
        LegalizedScalarTerminator::StructuralCase {
            path,
            cases,
            indices,
            ..
        } => {
            super::integer_arithmetic::visit_path_runtime_indices(path, &mut visit);
            for index in indices {
                visit(index.operand.value);
            }
            for case in cases {
                for binding in &case.structural_bindings {
                    super::integer_arithmetic::visit_path_runtime_indices(
                        &binding.semantic.argument.path,
                        &mut visit,
                    );
                    for index in &binding.indices {
                        visit(index.operand.value);
                    }
                }
            }
        }
        LegalizedScalarTerminator::EliminateEmpty { path, .. } => {
            super::integer_arithmetic::visit_path_runtime_indices(path, &mut visit);
        }
        LegalizedScalarTerminator::Crash { .. } => {}
        LegalizedScalarTerminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for &value in operands {
                visit(value);
            }
            if let Some(regs) = restored_registers {
                super::integer_arithmetic::visit_path_runtime_indices(&regs.path, &mut visit);
                for index in &regs.indices {
                    visit(index.operand.value);
                }
            }
        }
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
        if self
            .entry_entries
            .last()
            .is_none_or(|last| last.value <= value)
        {
            self.entry_entries.push(entry);
        } else {
            let insert_index = self
                .entry_entries
                .partition_point(|existing| existing.value <= value);
            self.entry_entries.insert(insert_index, entry);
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

fn alloc_vec_scratch(
    state: &mut Builder<'_>,
    vec128_class: RegisterClassId,
    scalar_type: ClosedScalarType,
    operand: u16,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let id = VirtualRegisterId(
        state
            .registers
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let instruction = SelectedInstructionId(
        state
            .instructions
            .len()
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    // Preserve the actual IEEE float scalar type (`f32`/`f64`) rather than
    // mistyping the scratch as `u128`: on AArch64 `vec128_class` is `FLOAT64`
    // (64-bit `d0..d31`), and on x86-64 it is `VECTOR128` (`xmm0..xmm15`).
    // Typing scalar float scratch as `IeeeFloat(_)` lets `runtime_spill` spill
    // and reload directly through an 8-byte float spill slot (`str d`/`ldr d`
    // or `vmovsd`) on both architectures.
    state.registers.push(VirtualRegister {
        id,
        scalar_type: scalar_type.as_checking(),
        class: vec128_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    Ok(id)
}

fn ensure_vec_operand(
    value: ValueId,
    expected: semantic_vocabulary::ScalarType,
    keys: NativeFloatRegKeys,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some((vec_reg, existing_type)) = state.live_float_registers.lookup(value) {
        if existing_type.as_checking() != expected {
            return Err(SelectedInstructionError::custody());
        }
        return Ok(vec_reg);
    }
    if let Some((_, f64_reg, site, value_type)) = state.resolve_float64(value) {
        if value_type.as_checking() != expected {
            return Err(SelectedInstructionError::custody());
        }
        if keys.uses_float64() {
            state.live_float_registers.insert_with_shadow_cap(
                value,
                f64_reg,
                site,
                value_type,
                false,
                keys.max_live_gpr_shadows,
            );
            return Ok(f64_reg);
        }
        let vec_reg = alloc_vec_scratch(state, keys.vec128_class, value_type, 1)?;
        state.emit(
            SelectedInstructionKind::Float64ToVector128,
            keys.float64_to_vec128_key
                .expect("non-unified float64 path requires float64_to_vec128_key"),
            &[f64_reg, vec_reg],
            super::super::value_provenance(value),
        )?;
        state.live_float_registers.insert_with_shadow_cap(
            value,
            vec_reg,
            site,
            value_type,
            false,
            keys.max_live_gpr_shadows,
        );
        return Ok(vec_reg);
    }
    let (_, gpr_reg, site, value_type) = state
        .resolve(value)
        .ok_or(SelectedInstructionError::custody())?;
    if value_type.as_checking() != expected {
        return Err(SelectedInstructionError::custody());
    }
    let vec_reg = alloc_vec_scratch(state, keys.vec128_class, value_type, 1)?;
    let (from_kind, from_key) = keys.gpr_to_vec_for(value_type);
    state.emit(
        from_kind,
        from_key,
        &[gpr_reg, vec_reg],
        super::super::value_provenance(value),
    )?;
    state.live_float_registers.insert_with_shadow_cap(
        value,
        vec_reg,
        site,
        value_type,
        false,
        keys.max_live_gpr_shadows,
    );
    Ok(vec_reg)
}

pub(crate) fn try_emit_immediate_constant(
    operation: &LegalizedScalarInstruction,
    state: &mut Builder<'_>,
) -> Result<bool, SelectedInstructionError> {
    let Some(reg_keys) = state.scalar_float_plan.keys else {
        return Ok(false);
    };
    let Some(imm_key) = reg_keys.materialize_imm_key else {
        return Ok(false);
    };
    let Some(result) = operation.result else {
        return Ok(false);
    };
    if !state.scalar_float_plan.is_vec_only(result.value) {
        return Ok(false);
    }
    let Some((format, bits)) =
        encodable_float_constant(operation, state.environment.target().architecture)
    else {
        return Ok(false);
    };
    let dst_vec = state.register(result.value, result.definition_site, result.scalar_type)?;
    state.registers[dst_vec.0 as usize].class = reg_keys.vec128_class;
    let provenance = operation_provenance(operation, vec![result.value]);
    state.emit(
        SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits },
        imm_key,
        &[dst_vec],
        provenance,
    )?;
    state.live_float_registers.insert(
        result.value,
        dst_vec,
        result.definition_site,
        result.scalar_type,
        true,
    );
    Ok(true)
}

pub(crate) fn fusable_branch_compare(
    instruction: &LegalizedScalarInstruction,
    target: target::NativeTarget,
) -> Option<(
    IeeeFloatFormat,
    semantic_vocabulary::IeeeFloatComparisonOperation,
)> {
    if classify_supported_float_op(instruction, target) != Some(SupportedFloatOp::Compare) {
        return None;
    }
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { realization, .. } =
        &instruction.kind
    else {
        return None;
    };
    let FloatOp::Compare(cmp) = realization.operation else {
        return None;
    };
    match (target.architecture, cmp) {
        (
            target::Architecture::X86_64,
            semantic_vocabulary::IeeeFloatComparisonOperation::Less
            | semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
            | semantic_vocabulary::IeeeFloatComparisonOperation::Greater
            | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
        ) => Some((realization.format, cmp)),
        (
            target::Architecture::Aarch64,
            semantic_vocabulary::IeeeFloatComparisonOperation::Equal
            | semantic_vocabulary::IeeeFloatComparisonOperation::NotEqual
            | semantic_vocabulary::IeeeFloatComparisonOperation::Less
            | semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
            | semantic_vocabulary::IeeeFloatComparisonOperation::Greater
            | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
        ) => Some((realization.format, cmp)),
        _ => None,
    }
}

pub(crate) fn emit_branch_compare(
    operation: &LegalizedScalarInstruction,
    state: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
        realization,
        arguments: values,
        ..
    } = &operation.kind
    else {
        return Err(SelectedInstructionError::custody());
    };
    let Some((format, cmp)) = fusable_branch_compare(operation, state.environment.target()) else {
        return Err(SelectedInstructionError::custody());
    };
    let reg_keys = state
        .scalar_float_plan
        .keys
        .ok_or(SelectedInstructionError::custody())?;
    let compare_flags_key = reg_keys
        .compare_flags_key
        .ok_or(SelectedInstructionError::custody())?;
    let scalar = realization.operation.result_type(format);
    let operand = realization.operation.operand_type(format);
    if result.scalar_type.as_checking() != scalar || values.len() != 2 {
        return Err(SelectedInstructionError::custody());
    }
    let lhs = ensure_vec_operand(values[0], operand, reg_keys, state)?;
    let rhs = ensure_vec_operand(values[1], operand, reg_keys, state)?;
    let swap_operands = match state.environment.target().architecture {
        target::Architecture::X86_64 => matches!(
            cmp,
            semantic_vocabulary::IeeeFloatComparisonOperation::Less
                | semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual
        ),
        target::Architecture::Aarch64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64
        | target::Architecture::Alpha
        | target::Architecture::Riscv64 => matches!(
            cmp,
            semantic_vocabulary::IeeeFloatComparisonOperation::Greater
                | semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual
        ),
    };
    let operands = if swap_operands {
        [rhs, lhs]
    } else {
        [lhs, rhs]
    };
    let provenance = operation_provenance(
        operation,
        values.iter().copied().chain([result.value]).collect(),
    );
    state.emit(
        SelectedInstructionKind::ScalarFloatCompareFlags { format },
        compare_flags_key,
        &operands,
        provenance,
    )
}

pub(crate) fn emit(
    operation: &LegalizedScalarInstruction,
    state: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let result = operation
        .result
        .ok_or(SelectedInstructionError::custody())?;
    let LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
        realization,
        arguments: values,
        ..
    } = &operation.kind
    else {
        return Err(SelectedInstructionError::custody());
    };
    let (arithmetic, format) = (&realization.operation, &realization.format);
    let form = IeeeFloatArithmeticForm {
        operation: *arithmetic,
        format: *format,
    };
    let scalar = arithmetic.result_type(*format);
    let operand = arithmetic.operand_type(*format);
    if !realization.supports_target(state.environment.target()) {
        return Err(SelectedInstructionError::custody());
    }
    if result.scalar_type.as_checking() != scalar || values.len() != form.operand_count() {
        return Err(SelectedInstructionError::custody());
    }

    if let Some(reg_keys) = state.scalar_float_plan.keys
        && let Some(supported) = classify_supported_float_op(operation, state.environment.target())
    {
        let mut vec_operands = [VirtualRegisterId(0); 3];
        let mut vec_operand_len = 0usize;
        for &value in values {
            vec_operands[vec_operand_len] = ensure_vec_operand(value, operand, reg_keys, state)?;
            vec_operand_len += 1;
        }
        let provenance = operation_provenance(
            operation,
            values.iter().copied().chain([result.value]).collect(),
        );
        match supported {
            SupportedFloatOp::Compare => {
                let output =
                    state.register(result.value, result.definition_site, result.scalar_type)?;
                state.emit(
                    SelectedInstructionKind::ScalarFloatCompareReg { form },
                    reg_keys.compare_key,
                    &[vec_operands[0], vec_operands[1], output],
                    provenance,
                )?;
                return Ok(Some(output));
            }
            SupportedFloatOp::Binary | SupportedFloatOp::Unary => {
                // A scratch result needs a second instruction to define the source
                // value. Preserve both identities there for exact foreign homes.
                // Only the arithmetic instruction settles the operation's work.
                let result_transport = || obligation_provenance(operation, &[result.value], &[]);
                let (kind, key, dst_operand_index) = match supported {
                    SupportedFloatOp::Binary => (
                        SelectedInstructionKind::ScalarFloatBinaryReg { form },
                        reg_keys.binary_key,
                        2u16,
                    ),
                    SupportedFloatOp::Unary => (
                        SelectedInstructionKind::ScalarFloatUnaryReg { form },
                        reg_keys.unary_key,
                        1u16,
                    ),
                    SupportedFloatOp::Compare => unreachable!(),
                };
                if state.scalar_float_plan.is_vec_only(result.value) {
                    let dst_vec =
                        state.register(result.value, result.definition_site, result.scalar_type)?;
                    state.registers[dst_vec.0 as usize].class = reg_keys.vec128_class;
                    vec_operands[vec_operand_len] = dst_vec;
                    vec_operand_len += 1;
                    state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                    state.live_float_registers.insert(
                        result.value,
                        dst_vec,
                        result.definition_site,
                        result.scalar_type,
                        true,
                    );
                    return Ok(None);
                }
                if state.scalar_float_plan.is_float64(result.value) {
                    let f64_out =
                        state.register(result.value, result.definition_site, result.scalar_type)?;
                    state.registers[f64_out.0 as usize].class = reg_keys.float64_class;
                    let live_reg = if reg_keys.uses_float64() {
                        vec_operands[vec_operand_len] = f64_out;
                        vec_operand_len += 1;
                        state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                        f64_out
                    } else {
                        let dst_vec = alloc_vec_scratch(
                            state,
                            reg_keys.vec128_class,
                            result.scalar_type,
                            dst_operand_index,
                        )?;
                        vec_operands[vec_operand_len] = dst_vec;
                        vec_operand_len += 1;
                        state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                        state.emit(
                            SelectedInstructionKind::Vector128ToFloat64,
                            reg_keys
                                .vec128_to_float64_key
                                .expect("non-unified float64 path requires vec128_to_float64_key"),
                            &[dst_vec, f64_out],
                            result_transport(),
                        )?;
                        dst_vec
                    };
                    state.float64_definitions.push((
                        result.value,
                        f64_out,
                        result.definition_site,
                        result.scalar_type,
                    ));
                    state.live_float_registers.insert_with_shadow_cap(
                        result.value,
                        live_reg,
                        result.definition_site,
                        result.scalar_type,
                        false,
                        reg_keys.max_live_gpr_shadows,
                    );
                    return Ok(None);
                }
                let dst_vec = alloc_vec_scratch(
                    state,
                    reg_keys.vec128_class,
                    result.scalar_type,
                    dst_operand_index,
                )?;
                vec_operands[vec_operand_len] = dst_vec;
                vec_operand_len += 1;
                state.emit(kind, key, &vec_operands[..vec_operand_len], provenance)?;
                let output =
                    state.register(result.value, result.definition_site, result.scalar_type)?;
                let (to_kind, to_key) = reg_keys.vec_to_gpr_for(result.scalar_type);
                state.emit(to_kind, to_key, &[dst_vec, output], result_transport())?;
                state.live_float_registers.insert_with_shadow_cap(
                    result.value,
                    dst_vec,
                    result.definition_site,
                    result.scalar_type,
                    false,
                    reg_keys.max_live_gpr_shadows,
                );
                return Ok(Some(output));
            }
        }
    }

    let mut registers = Vec::with_capacity(values.len() + 1);
    for value in values {
        let (_, register, _, value_type) = state
            .resolve(*value)
            .ok_or(SelectedInstructionError::custody())?;
        if value_type.as_checking() != operand {
            return Err(SelectedInstructionError::custody());
        }
        registers.push(register);
    }
    let keys = state.constraints;
    let key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::NearestIeeeFloatArithmetic(form))
        .ok_or(SelectedInstructionError::custody())?;
    let output = state.register(result.value, result.definition_site, result.scalar_type)?;
    registers.push(output);
    state.emit(
        SelectedInstructionKind::NearestIeeeFloatArithmetic { form },
        key,
        &registers,
        operation_provenance(
            operation,
            values.iter().copied().chain([result.value]).collect(),
        ),
    )?;
    Ok(Some(output))
}

fn propagate_float64_fp_uses_csr<T>(
    binding_edges: &[(usize, usize)],
    candidates: &mut [T],
    is_unsupported: impl Fn(&T) -> bool,
    has_fp_use: impl Fn(&T) -> bool,
    mark_fp_use: impl Fn(&mut T),
) {
    let candidate_count = candidates.len();
    let mut reverse_offsets = vec![0usize; candidate_count + 1];
    let mut valid_edge_count = 0usize;
    for &(arg_slot, param_slot) in binding_edges {
        if !is_unsupported(&candidates[arg_slot]) && !is_unsupported(&candidates[param_slot]) {
            reverse_offsets[param_slot + 1] += 1;
            valid_edge_count += 1;
        }
    }
    if valid_edge_count == 0 {
        return;
    }
    for candidate_index in 0..candidate_count {
        reverse_offsets[candidate_index + 1] += reverse_offsets[candidate_index];
    }
    // Scatter directly using `reverse_offsets[param_slot]` as write cursors, then
    // shift right by one to restore CSR bucket bounds without a separate cursor vec.
    let mut reverse_args = vec![0usize; valid_edge_count];
    for &(arg_slot, param_slot) in binding_edges {
        if !is_unsupported(&candidates[arg_slot]) && !is_unsupported(&candidates[param_slot]) {
            let write_slot = reverse_offsets[param_slot];
            reverse_args[write_slot] = arg_slot;
            reverse_offsets[param_slot] = write_slot + 1;
        }
    }
    reverse_offsets.copy_within(0..candidate_count, 1);
    reverse_offsets[0] = 0;
    let mut worklist = Vec::new();
    for (candidate_index, candidate) in candidates.iter().enumerate() {
        if !is_unsupported(candidate) && has_fp_use(candidate) {
            worklist.push(candidate_index);
        }
    }
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let param_slot = worklist[head_index];
        head_index += 1;
        for &arg_slot in &reverse_args[reverse_offsets[param_slot]..reverse_offsets[param_slot + 1]]
        {
            if !has_fp_use(&candidates[arg_slot]) {
                mark_fp_use(&mut candidates[arg_slot]);
                worklist.push(arg_slot);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::selection::value_transport;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::*;
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedScalarType, EdgeId, IeeeFloatFormat, MachineId, OperationId, ValueId,
    };
    use target::NativeTarget;
    use target_vocabulary::NearestIeeeFloatArithmeticRealization;

    fn f64_ty() -> ClosedScalarType {
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64)
    }

    fn bool_ty() -> ClosedScalarType {
        ClosedScalarType::Boolean
    }

    fn def(
        id: u64,
        block: u64,
        node: u32,
        scalar_type: ClosedScalarType,
    ) -> LegalizedValueDefinition {
        LegalizedValueDefinition {
            value: ValueId::new(id).unwrap(),
            scalar_type,
            definition_site: ValueDefinitionSite::Node {
                block: BlockId::new(block).unwrap(),
                node,
            },
        }
    }

    fn fp_inst(
        operation_id: u64,
        result: LegalizedValueDefinition,
        operation: FloatOp,
        arguments: Vec<ValueId>,
    ) -> LegalizedScalarInstruction {
        LegalizedScalarInstruction {
            operation: OperationId::new(operation_id).unwrap(),
            result: Some(result),
            kind: LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                realization: NearestIeeeFloatArithmeticRealization {
                    operation,
                    format: IeeeFloatFormat::Binary64,
                    x86_scalar_fma: None,
                },
                arguments,
            },
            work: vec![],
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: vec![],
        }
    }

    #[test]
    fn scalar_float_plan_keeps_intra_segment_intermediates_vec_only_on_aarch64_and_x86_64() {
        let v_x = ValueId::new(1).unwrap();
        let v_y = ValueId::new(2).unwrap();
        let v_mul = ValueId::new(3).unwrap();
        let v_add = ValueId::new(4).unwrap();
        let v_cmp = ValueId::new(5).unwrap();
        let block = LegalizedScalarBlock {
            id: BlockId::new(1).unwrap(),
            parameters: vec![],
            structural_parameters: Vec::new().into(),
            instructions: vec![
                // v_mul = x * x (only consumed by v_add in same segment -> vec-only)
                fp_inst(1, def(3, 1, 0, f64_ty()), FloatOp::Multiply, vec![v_x, v_x]),
                // v_add = v_mul + y (consumed by Return AND v_cmp -> escapes to GPR)
                fp_inst(2, def(4, 1, 1, f64_ty()), FloatOp::Add, vec![v_mul, v_y]),
                // v_cmp = v_add > y (Compare -> outputs GPR Boolean)
                fp_inst(
                    3,
                    def(5, 1, 2, bool_ty()),
                    FloatOp::Compare(Rel::Greater),
                    vec![v_add, v_y],
                ),
            ],
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                value: LegalizedScalarReturnValue::Value {
                    value: v_add,
                    scalar_type: f64_ty(),
                },
                work: vec![],
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: vec![],
            }),
        };
        let arm_target = NativeTarget::macos_arm64();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap();
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: vec![],
            entry_block: BlockId::new(1).unwrap(),
            structural: None,
            blocks: vec![block],
        };
        let required = value_transport::required_values(&func, &[], Default::default());

        let arm_env =
            register_environment::baseline_target_register_environment(arm_target).unwrap();
        let arm_keys = arm_env.selected_keys();
        let arm_plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_keys,
            arm_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(arm_plan.keys.is_some());
        assert!(arm_plan.is_vec_only(v_mul));
        assert!(!arm_plan.is_vec_only(v_add));
        assert!(!arm_plan.is_vec_only(v_cmp));

        // Baseline x86-64 uses SSE2 ScalarFloat*Reg selection and keeps
        // intra-segment intermediates in XMM registers.
        let x86_target = NativeTarget::linux_x64();
        let x86_env =
            register_environment::baseline_target_register_environment(x86_target).unwrap();
        let x86_keys = x86_env.selected_keys();
        let x86_plan = ScalarFloatPlan::analyze(
            &func,
            x86_target,
            &x86_keys,
            x86_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(x86_plan.keys.is_some());
        assert!(x86_plan.keys.unwrap().uses_float64());
        assert!(x86_plan.is_vec_only(v_mul));
        assert!(!x86_plan.is_vec_only(v_add));
        assert!(!x86_plan.is_vec_only(v_cmp));
    }

    #[test]
    fn scalar_float_plan_keeps_entry_param_and_return_vec_only_when_barrier_free() {
        let arm_target = NativeTarget::macos_arm64();
        let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        let v_param = ValueId::new(1).unwrap();
        let v_cmp = ValueId::new(2).unwrap();
        let v_sum = ValueId::new(3).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let b3 = BlockId::new(3).unwrap();
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: vec![LegalizedScalarParameter {
                value: v_param,
                scalar_type: f64_ty(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: call_plan.parameters[0].clone(),
            }],
            entry_block: b1,
            structural: None,
            blocks: vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: vec![],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![fp_inst(
                        1,
                        def(2, 1, 0, bool_ty()),
                        FloatOp::Compare(Rel::Greater),
                        vec![v_param, v_param],
                    )],
                    terminator: LegalizedScalarTerminator::Conditional {
                        condition: v_cmp,
                        when_true: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: vec![],
                            work: vec![],
                            structural_bindings: vec![],
                            cleanup_calls: vec![],
                        },
                        when_false: LegalizedScalarSuccessor {
                            edge: EdgeId::new(2).unwrap(),
                            target: b3,
                            bindings: vec![],
                            work: vec![],
                            structural_bindings: vec![],
                            cleanup_calls: vec![],
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: vec![],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(3).unwrap(),
                        value: LegalizedScalarReturnValue::Value {
                            value: v_param,
                            scalar_type: f64_ty(),
                        },
                        work: vec![],
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    }),
                },
                LegalizedScalarBlock {
                    id: b3,
                    parameters: vec![],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![fp_inst(
                        2,
                        def(3, 3, 0, f64_ty()),
                        FloatOp::Add,
                        vec![v_param, v_param],
                    )],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(4).unwrap(),
                        value: LegalizedScalarReturnValue::Value {
                            value: v_sum,
                            scalar_type: f64_ty(),
                        },
                        work: vec![],
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    }),
                },
            ],
        };
        let required = value_transport::required_values(&func, &[], Default::default());
        let arm_env =
            register_environment::baseline_target_register_environment(arm_target).unwrap();
        let arm_keys = arm_env.selected_keys();
        let plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_keys,
            arm_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(plan.is_entry_vec_only(v_param));
        assert!(plan.is_vec_only(v_sum));
        // Disabling entry vector parameters (e.g. hardware entries) keeps v_param in GPR.
        let no_entry_plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_keys,
            arm_env.constraints(),
            &required,
            &[],
            false,
        );
        assert!(!no_entry_plan.is_entry_vec_only(v_param));
        assert!(no_entry_plan.is_vec_only(v_sum));
    }

    #[test]
    fn scalar_float_plan_rejects_entry_param_used_after_barrier() {
        let arm_target = NativeTarget::macos_arm64();
        let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        let v_param = ValueId::new(1).unwrap();
        let v_call = ValueId::new(2).unwrap();
        let v_sum = ValueId::new(3).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let call_inst = LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: Some(def(2, 1, 0, f64_ty())),
            kind: LegalizedScalarInstructionKind::Call(LegalizedScalarCall {
                suspension_crossing: None,
                source: target_vocabulary::NativeCallOrigin::Authored,
                target: target_vocabulary::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
                call_plan: call_plan.clone(),
                arguments: vec![LegalizedScalarArgument::Scalar {
                    source: operation_operands::values::AbstractResult {
                        value: v_param,
                        scalar_type: f64_ty().as_checking(),
                    },
                    placement: call_plan.parameters[0].clone(),
                }],
                result_placement: call_plan.result.clone(),
                structural_result: None,
                descriptor_origins: vec![],
                access_bindings: vec![],
                claim_transfers: vec![],
                requirement_obligations: vec![],
                crash_continuations: vec![],
            }),
            work: vec![],
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: vec![],
        };
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: vec![LegalizedScalarParameter {
                value: v_param,
                scalar_type: f64_ty(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: call_plan.parameters[0].clone(),
            }],
            entry_block: b1,
            structural: None,
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![
                    call_inst,
                    // Using v_param AFTER the call must keep v_param in GPR, while v_call
                    // and v_sum (produced after the call) stay vec_only!
                    fp_inst(
                        2,
                        def(3, 1, 1, f64_ty()),
                        FloatOp::Add,
                        vec![v_call, v_param],
                    ),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_sum,
                        scalar_type: f64_ty(),
                    },
                    work: vec![],
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![],
                }),
            }],
        };
        let required = value_transport::required_values(&func, &[], Default::default());
        let arm_env =
            register_environment::baseline_target_register_environment(arm_target).unwrap();
        let arm_keys = arm_env.selected_keys();
        let plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_keys,
            arm_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(!plan.is_entry_vec_only(v_param));
        assert!(plan.is_vec_only(v_call));
        assert!(plan.is_vec_only(v_sum));
    }

    #[test]
    fn scalar_float_plan_admits_encodable_float_constants_only_on_aarch64() {
        let arm_target = NativeTarget::macos_arm64();
        let x64_target = NativeTarget::linux_x64();
        let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        let v_param = ValueId::new(1).unwrap();
        let v_k15 = ValueId::new(2).unwrap();
        let v_k0 = ValueId::new(3).unwrap();
        let v_kbad = ValueId::new(4).unwrap();
        let v_s1 = ValueId::new(5).unwrap();
        let v_s2 = ValueId::new(6).unwrap();
        let v_s3 = ValueId::new(7).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let const_inst =
            |operation_id: u64, raw_bits: u64, node: u32, bits: u64| LegalizedScalarInstruction {
                operation: OperationId::new(operation_id).unwrap(),
                result: Some(def(raw_bits, 1, node, f64_ty())),
                kind: LegalizedScalarInstructionKind::Constant(
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(bits)),
                ),
                work: vec![],
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: vec![],
            };
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: vec![LegalizedScalarParameter {
                value: v_param,
                scalar_type: f64_ty(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: call_plan.parameters[0].clone(),
            }],
            entry_block: b1,
            structural: None,
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: vec![],
                structural_parameters: Vec::new().into(),
                instructions: vec![
                    const_inst(1, 2, 0, 1.5_f64.to_bits()),
                    const_inst(2, 3, 1, 0.0_f64.to_bits()),
                    const_inst(3, 4, 2, (-0.0625_f64).to_bits()),
                    fp_inst(
                        4,
                        def(5, 1, 3, f64_ty()),
                        FloatOp::Add,
                        vec![v_param, v_k15],
                    ),
                    fp_inst(5, def(6, 1, 4, f64_ty()), FloatOp::Add, vec![v_s1, v_k0]),
                    fp_inst(6, def(7, 1, 5, f64_ty()), FloatOp::Add, vec![v_s2, v_kbad]),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: v_s3,
                        scalar_type: f64_ty(),
                    },
                    work: vec![],
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: vec![],
                }),
            }],
        };
        let required = value_transport::required_values(&func, &[], Default::default());
        let arm_env =
            register_environment::baseline_target_register_environment(arm_target).unwrap();
        let arm_plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_env.selected_keys(),
            arm_env.constraints(),
            &required,
            &[],
            true,
        );
        // Positive: `1.5` (`fmov d, #imm8`) and `+0.0` (`movi d, #0`) stay vec_only.
        assert!(arm_plan.is_vec_only(v_k15));
        assert!(arm_plan.is_vec_only(v_k0));
        // Negative: `-0.0625` (exponent 2^-4) is not encodable as `fmov #imm8` and stays GPR.
        assert!(!arm_plan.is_vec_only(v_kbad));

        // On x86-64, `+0.0` (`vpxor xmm, xmm, xmm`) stays vec_only, while `1.5` stays GPR.
        let x64_env =
            register_environment::baseline_target_register_environment(x64_target).unwrap();
        let x64_plan = ScalarFloatPlan::analyze(
            &func,
            x64_target,
            &x64_env.selected_keys(),
            x64_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(!x64_plan.is_vec_only(v_k15));
        assert!(x64_plan.is_vec_only(v_k0));
    }

    #[test]
    fn scalar_float_plan_promotes_loop_header_and_cross_call_floats_where_callee_saved() {
        let arm_target = NativeTarget::macos_arm64();
        let x64_target = NativeTarget::linux_x64();
        let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
        let fn_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        let callee_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let v_entry = ValueId::new(1).unwrap();
        let v_loop = ValueId::new(2).unwrap();
        let v_sum = ValueId::new(3).unwrap();
        let v_called = ValueId::new(4).unwrap();
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: fn_plan.clone(),
            parameters: vec![LegalizedScalarParameter {
                value: v_entry,
                scalar_type: f64_ty(),
                placement: fn_plan.parameters[0].clone(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
            }],
            entry_block: b1,
            structural: None,
            blocks: vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: vec![],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: vec![operation_operands::values::ValueBinding {
                                parameter: v_loop,
                                argument: v_entry,
                                scalar_type: f64_ty().as_checking(),
                            }],
                            structural_bindings: vec![],
                            cleanup_calls: vec![],
                            work: vec![],
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: vec![LegalizedValueDefinition {
                        value: v_loop,
                        scalar_type: f64_ty(),
                        definition_site: ValueDefinitionSite::BlockParameter {
                            block: b2,
                            position: 0,
                        },
                    }],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![
                        fp_inst(
                            1,
                            def(3, 2, 0, f64_ty()),
                            FloatOp::Add,
                            vec![v_loop, v_loop],
                        ),
                        LegalizedScalarInstruction {
                            operation: OperationId::new(2).unwrap(),
                            result: Some(def(4, 2, 1, f64_ty())),
                            kind: LegalizedScalarInstructionKind::Call(LegalizedScalarCall {
                                suspension_crossing: None,
                                descriptor_origins: vec![],
                                access_bindings: vec![],
                                source: target_vocabulary::NativeCallOrigin::Authored,
                                target: target_vocabulary::NativeCallTarget::Machine(
                                    MachineId::new(2).unwrap(),
                                ),
                                call_plan: callee_plan.clone(),
                                arguments: vec![LegalizedScalarArgument::Scalar {
                                    source: operation_operands::values::AbstractResult {
                                        value: v_sum,
                                        scalar_type: f64_ty().as_checking(),
                                    },
                                    placement: callee_plan.parameters[0].clone(),
                                }],
                                result_placement: callee_plan.result.clone(),
                                structural_result: None,
                                claim_transfers: vec![],
                                requirement_obligations: vec![],
                                crash_continuations: vec![],
                            }),
                            work: vec![],
                            effect: EffectLink {
                                input: 0,
                                output: 0,
                            },
                            ownership: vec![],
                        },
                    ],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(2).unwrap(),
                            target: b2,
                            bindings: vec![operation_operands::values::ValueBinding {
                                parameter: v_loop,
                                argument: v_called,
                                scalar_type: f64_ty().as_checking(),
                            }],
                            structural_bindings: vec![],
                            cleanup_calls: vec![],
                            work: vec![],
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    },
                },
            ],
        };
        let required = value_transport::required_values(&func, &[], Default::default());
        let arm_env =
            register_environment::baseline_target_register_environment(arm_target).unwrap();
        let arm_plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_env.selected_keys(),
            arm_env.constraints(),
            &required,
            &[],
            true,
        );
        // Positive: loop header `v_loop`, entry param `v_entry`, and call result `v_called`
        // feeding `v_loop` over the backedge stay in callee-saved `FLOAT64`.
        assert!(arm_plan.is_float64(v_loop));
        assert!(arm_plan.is_float64(v_entry));
        assert!(arm_plan.is_float64(v_called));
        assert!(arm_plan.is_vec_only(v_sum));

        // Negative: pinned values must not be promoted to `FLOAT64`.
        let pinned_plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_env.selected_keys(),
            arm_env.constraints(),
            &required,
            &[v_loop],
            true,
        );
        assert!(!pinned_plan.is_float64(v_loop));

        // System V x86-64 has no callee-saved XMM registers, so functions with
        // calls leave `float64_values` empty while keeping intra-segment math
        // in XMM (`v_sum` stays vec-only).
        let x64_env =
            register_environment::baseline_target_register_environment(x64_target).unwrap();
        let x64_plan = ScalarFloatPlan::analyze(
            &func,
            x64_target,
            &x64_env.selected_keys(),
            x64_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(x64_plan.is_vec_only(v_sum));
        assert!(!x64_plan.is_float64(v_loop));
        assert!(!x64_plan.is_float64(v_called));

        // Microsoft x64 preserves xmm6..xmm15 across MicrosoftX64 calls, so
        // cross-call loop-carried floats stay in XMM on Windows x86-64 only
        // when calls use MicrosoftX64; SystemVAMD64 calls still clobber all XMMs.
        let win_x64_target = NativeTarget::windows_x64();
        let win_x64_env =
            register_environment::baseline_target_register_environment(win_x64_target).unwrap();
        let mut win_x64_func = func.clone();
        let win_callee_plan = evaluate_call_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        for block in &mut win_x64_func.blocks {
            for instruction in &mut block.instructions {
                if let LegalizedScalarInstructionKind::Call(call) = &mut instruction.kind {
                    call.call_plan = win_callee_plan.clone();
                }
            }
        }
        let win_x64_plan = ScalarFloatPlan::analyze(
            &win_x64_func,
            win_x64_target,
            &win_x64_env.selected_keys(),
            win_x64_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(win_x64_plan.is_float64(v_loop));
        assert!(win_x64_plan.is_float64(v_called));
        assert!(win_x64_plan.is_vec_only(v_sum));

        let mut win_sysv_func = win_x64_func;
        let sysv_callee_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        for block in &mut win_sysv_func.blocks {
            for instruction in &mut block.instructions {
                if let LegalizedScalarInstructionKind::Call(call) = &mut instruction.kind {
                    call.call_plan = sysv_callee_plan.clone();
                }
            }
        }
        let win_sysv_plan = ScalarFloatPlan::analyze(
            &win_sysv_func,
            win_x64_target,
            &win_x64_env.selected_keys(),
            win_x64_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(!win_sysv_plan.is_float64(v_loop));
        assert!(!win_sysv_plan.is_float64(v_called));
        assert!(win_sysv_plan.is_vec_only(v_sum));
    }

    #[test]
    fn csr_backward_fp_use_propagation_handles_chains_cycles_and_unsupported_stops() {
        // Tuple: (has_fp_use, unsupported)
        let mut candidates = vec![
            (false, false),
            (false, false),
            (true, false),
            (false, true),
            (false, false),
        ];
        // Chain 0 -> 1 -> 2 (seeded), cycle 1 -> 0, blocked 4 -> 3 -> 2 (3 is unsupported).
        let binding_edges = [(0, 1), (1, 2), (1, 0), (3, 2), (4, 3)];
        propagate_float64_fp_uses_csr(
            &binding_edges,
            &mut candidates,
            |candidate| candidate.1,
            |candidate| candidate.0,
            |candidate| candidate.0 = true,
        );
        assert!(candidates[0].0);
        assert!(candidates[1].0);
        assert!(candidates[2].0);
        assert!(!candidates[3].0);
        assert!(!candidates[4].0);
    }

    #[test]
    fn csr_backward_fp_use_propagation_handles_multi_fan_in_and_empty_buckets() {
        // Empty buckets (0, 2, 5) interspersed with multi-fan-in buckets (3, 6) and
        // an unsupported node (4) verify in-place CSR cursor restoration.
        let mut candidates = vec![
            (false, false), // 0: empty bucket, reached from 3
            (false, false), // 1: empty bucket, reached from 3
            (false, false), // 2: unreachable isolated
            (false, false), // 3: reached from 6 (fan-in from 0, 1)
            (false, true),  // 4: unsupported barrier
            (false, false), // 5: feeds 4 only -> stays false
            (true, false),  // 6: seeded (fan-in from 3, 4)
        ];
        let binding_edges = [(5, 4), (0, 3), (4, 6), (1, 3), (3, 6)];
        propagate_float64_fp_uses_csr(
            &binding_edges,
            &mut candidates,
            |candidate| candidate.1,
            |candidate| candidate.0,
            |candidate| candidate.0 = true,
        );
        assert!(candidates[0].0);
        assert!(candidates[1].0);
        assert!(!candidates[2].0);
        assert!(candidates[3].0);
        assert!(!candidates[4].0);
        assert!(!candidates[5].0);
        assert!(candidates[6].0);
    }

    #[test]
    fn scalar_float_plan_treats_edge_cleanup_calls_as_barriers_escapes_and_xmm_clobbers() {
        let arm_target = NativeTarget::macos_arm64();
        let x64_target = NativeTarget::linux_x64();
        let f64_shape = calling_conventions::ValueShape::for_internal_scalar(f64_ty()).unwrap();
        let fn_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: Some(f64_shape),
            },
        )
        .unwrap();
        let cleanup_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(arm_target),
            &CallSignature {
                parameters: vec![f64_shape],
                result: None,
            },
        )
        .unwrap();
        let b1 = BlockId::new(1).unwrap();
        let b2 = BlockId::new(2).unwrap();
        let v_param = ValueId::new(1).unwrap();
        let v_loop = ValueId::new(2).unwrap();
        let v_sum = ValueId::new(3).unwrap();
        let v_after = ValueId::new(4).unwrap();
        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: fn_plan.clone(),
            parameters: vec![LegalizedScalarParameter {
                value: v_param,
                scalar_type: f64_ty(),
                placement: fn_plan.parameters[0].clone(),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
            }],
            entry_block: b1,
            structural: None,
            blocks: vec![
                LegalizedScalarBlock {
                    id: b1,
                    parameters: vec![],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![fp_inst(
                        1,
                        def(3, 1, 0, f64_ty()),
                        FloatOp::Add,
                        vec![v_param, v_param],
                    )],
                    terminator: LegalizedScalarTerminator::Jump {
                        successor: LegalizedScalarSuccessor {
                            edge: EdgeId::new(1).unwrap(),
                            target: b2,
                            bindings: vec![operation_operands::values::ValueBinding {
                                parameter: v_loop,
                                argument: v_param,
                                scalar_type: f64_ty().as_checking(),
                            }],
                            structural_bindings: vec![],
                            cleanup_calls: vec![(
                                target_vocabulary::CallSiteOwner::CleanupAction {
                                    edge: EdgeId::new(1).unwrap(),
                                    action_ordinal: 0,
                                },
                                LegalizedScalarCall {
                                    suspension_crossing: None,
                                    descriptor_origins: vec![],
                                    access_bindings: vec![],
                                    source: target_vocabulary::NativeCallOrigin::Authored,
                                    target: target_vocabulary::NativeCallTarget::Machine(
                                        MachineId::new(2).unwrap(),
                                    ),
                                    call_plan: cleanup_plan.clone(),
                                    arguments: vec![LegalizedScalarArgument::Scalar {
                                        source: operation_operands::values::AbstractResult {
                                            value: v_sum,
                                            scalar_type: f64_ty().as_checking(),
                                        },
                                        placement: cleanup_plan.parameters[0].clone(),
                                    }],
                                    result_placement: None,
                                    structural_result: None,
                                    claim_transfers: vec![],
                                    requirement_obligations: vec![],
                                    crash_continuations: vec![],
                                },
                            )],
                            work: vec![],
                        },
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    },
                },
                LegalizedScalarBlock {
                    id: b2,
                    parameters: vec![LegalizedValueDefinition {
                        value: v_loop,
                        scalar_type: f64_ty(),
                        definition_site: ValueDefinitionSite::BlockParameter {
                            block: b2,
                            position: 0,
                        },
                    }],
                    structural_parameters: Vec::new().into(),
                    instructions: vec![fp_inst(
                        2,
                        def(4, 2, 0, f64_ty()),
                        FloatOp::Add,
                        vec![v_loop, v_param],
                    )],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(2).unwrap(),
                        value: LegalizedScalarReturnValue::Value {
                            value: v_after,
                            scalar_type: f64_ty(),
                        },
                        work: vec![],
                        effect: EffectLink {
                            input: 0,
                            output: 0,
                        },
                        ownership: vec![],
                    }),
                },
            ],
        };
        let required = value_transport::required_values(&func, &[], Default::default());
        let arm_env =
            register_environment::baseline_target_register_environment(arm_target).unwrap();
        let arm_plan = ScalarFloatPlan::analyze(
            &func,
            arm_target,
            &arm_env.selected_keys(),
            arm_env.constraints(),
            &required,
            &[],
            true,
        );
        // Edge cleanup call on b1->b2 is a barrier for entry parameter v_param
        // used in b2, and marks v_sum (passed to the cleanup call) as escaping to GPR.
        assert!(!arm_plan.is_entry_vec_only(v_param));
        assert!(!arm_plan.is_vec_only(v_sum));
        assert!(!arm_plan.is_float64(v_sum));

        // On System V x86-64, terminator cleanup calls clobber all XMM registers,
        // so cross-block float64 residency must stay disabled.
        let x64_env =
            register_environment::baseline_target_register_environment(x64_target).unwrap();
        let x64_plan = ScalarFloatPlan::analyze(
            &func,
            x64_target,
            &x64_env.selected_keys(),
            x64_env.constraints(),
            &required,
            &[],
            true,
        );
        assert!(!x64_plan.is_float64(v_loop));
    }
}
