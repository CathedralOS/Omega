use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::value_transport::{
    RequiredValues, is_dead_elidable_scalar,
};
use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarTerminator,
};
use register_model::{RegisterClassId, RegisterConstraintKey};
use selected_instructions::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation as FloatOp, SelectedConstraintKeys,
    SelectedInstructionId, VirtualRegister, VirtualRegisterOrigin,
};
use semantic_vocabulary::{ClosedScalarType, IeeeFloatComparisonOperation as Rel, ValueId};

const MAX_PURE_VEC_LIVE: usize = 12;
const MAX_LIVE_GPR_SHADOWS: usize = 12;

#[derive(Clone, Copy)]
struct NativeFloatRegKeys {
    vec128_class: RegisterClassId,
    binary_key: RegisterConstraintKey,
    unary_key: RegisterConstraintKey,
    compare_key: RegisterConstraintKey,
    from_gpr64_key: RegisterConstraintKey,
    to_gpr64_key: RegisterConstraintKey,
}

impl NativeFloatRegKeys {
    fn resolve(
        architecture: target::Architecture,
        keys: &SelectedConstraintKeys,
        catalog: &register_model::PreparedRegisterConstraintCatalog,
    ) -> Option<Self> {
        // Only enable direct `ScalarFloat*Reg` selection on AArch64 where
        // `fadd`/`fsub`/`fmul`/`fdiv`/`fsqrt`/`fcvt`/`fcmp`+`cset` are baseline
        // ARMv8-A instructions. On x86-64, `ScalarFloat*Reg` currently uses
        // VEX/AVX encodings outside the baseline SSE2 target contract.
        if architecture != target::Architecture::Aarch64 {
            return None;
        }
        let binary_key = keys.scalar_float_binary_reg?;
        let unary_key = keys.scalar_float_unary_reg?;
        let compare_key = keys.scalar_float_compare_reg?;
        let from_gpr64_key = keys.packed_from_gpr64_zero_extend?;
        let to_gpr64_key = keys.packed_to_gpr64?;

        let binary_row = catalog.constraint(binary_key)?;
        let unary_row = catalog.constraint(unary_key)?;
        let compare_row = catalog.constraint(compare_key)?;
        let from_row = catalog.constraint(from_gpr64_key)?;
        let to_row = catalog.constraint(to_gpr64_key)?;

        let vec128_class = binary_row.operands.first()?.class;
        if binary_row.operands.len() != 3
            || binary_row.operands[1].class != vec128_class
            || binary_row.operands[2].class != vec128_class
            || unary_row.operands.len() != 2
            || unary_row.operands[0].class != vec128_class
            || unary_row.operands[1].class != vec128_class
            || compare_row.operands.len() != 3
            || compare_row.operands[0].class != vec128_class
            || compare_row.operands[1].class != vec128_class
            || from_row.operands.len() != 2
            || from_row.operands[1].class != vec128_class
            || to_row.operands.len() != 2
            || to_row.operands[0].class != vec128_class
        {
            return None;
        }
        Some(Self {
            vec128_class,
            binary_key,
            unary_key,
            compare_key,
            from_gpr64_key,
            to_gpr64_key,
        })
    }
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
        _ => None,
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
    )
}

/// Per-function plan deciding which `NearestIeeeFloatArithmetic` operations
/// select direct `ScalarFloat*Reg` instructions and which intermediate float
/// values can stay exclusively in `VECTOR128` registers without a GPR shadow.
#[derive(Default)]
pub(crate) struct ScalarFloatPlan {
    keys: Option<NativeFloatRegKeys>,
    /// Sorted list of `ValueId`s defined by supported `Binary`/`Unary` FP ops
    /// whose result stays solely in `VECTOR128` (no `PackedToGpr64` emitted).
    vec_only_values: Vec<ValueId>,
}

impl ScalarFloatPlan {
    pub(crate) fn analyze(
        source: &LegalizedScalarFunction,
        target: target::NativeTarget,
        keys: &SelectedConstraintKeys,
        catalog: &register_model::PreparedRegisterConstraintCatalog,
        required_values: &RequiredValues,
        pinned_values: &[ValueId],
    ) -> Self {
        let Some(reg_keys) = NativeFloatRegKeys::resolve(target.architecture, keys, catalog) else {
            return Self::default();
        };

        // 1. Collect all candidate `Binary`/`Unary` FP results.
        struct Candidate {
            value: ValueId,
            block_index: usize,
            def_index: usize,
            segment: usize,
            last_use_index: usize,
            escapes_to_gpr: bool,
        }

        let mut candidates: Vec<Candidate> = Vec::new();
        let mut block_segments: Vec<Vec<usize>> = Vec::with_capacity(source.blocks.len());
        for (block_index, block) in source.blocks.iter().enumerate() {
            let mut segment = 0usize;
            let mut segs = Vec::with_capacity(block.instructions.len());
            for (index, instruction) in block.instructions.iter().enumerate() {
                if is_float_vec_barrier(instruction) {
                    segment += 1;
                }
                segs.push(segment);
                if matches!(
                    classify_supported_float_op(instruction, target),
                    Some(SupportedFloatOp::Binary | SupportedFloatOp::Unary)
                ) && let Some(result) = instruction.result
                {
                    candidates.push(Candidate {
                        value: result.value,
                        block_index,
                        def_index: index,
                        segment,
                        last_use_index: index,
                        escapes_to_gpr: false,
                    });
                }
            }
            block_segments.push(segs);
        }
        if candidates.is_empty() {
            return Self {
                keys: Some(reg_keys),
                vec_only_values: Vec::new(),
            };
        }
        candidates.sort_unstable_by_key(|candidate| candidate.value);

        // 2. Mark pinned values as escaping to GPR.
        for value in pinned_values {
            if let Ok(slot) = candidates.binary_search_by_key(value, |c| c.value) {
                candidates[slot].escapes_to_gpr = true;
            }
        }

        // 3. Scan every live instruction and terminator use.
        for (block_index, block) in source.blocks.iter().enumerate() {
            for (index, instruction) in block.instructions.iter().enumerate() {
                if is_dead_elidable_scalar(instruction, required_values) {
                    continue;
                }
                let is_supported_fp_consumer =
                    classify_supported_float_op(instruction, target).is_some();
                let seg = block_segments[block_index][index];
                instruction.visit_scalar_operands(|value| {
                    if let Ok(slot) = candidates.binary_search_by_key(&value, |c| c.value) {
                        let candidate = &mut candidates[slot];
                        if !is_supported_fp_consumer
                            || candidate.block_index != block_index
                            || candidate.segment != seg
                            || index <= candidate.def_index
                        {
                            candidate.escapes_to_gpr = true;
                        } else if index > candidate.last_use_index {
                            candidate.last_use_index = index;
                        }
                    }
                });
            }
            visit_terminator_live_values(&block.terminator, required_values, |value| {
                if let Ok(slot) = candidates.binary_search_by_key(&value, |c| c.value) {
                    candidates[slot].escapes_to_gpr = true;
                }
            });
        }

        // 4. Enforce simultaneous live pure-FP cap per block so register
        // pressure stays well within AArch64's allocatable `q` registers.
        let mut by_block: Vec<Vec<usize>> = vec![Vec::new(); source.blocks.len()];
        for (slot, candidate) in candidates.iter().enumerate() {
            if !candidate.escapes_to_gpr {
                by_block[candidate.block_index].push(slot);
            }
        }
        let mut vec_only_values = Vec::new();
        for (block_index, slots) in by_block.into_iter().enumerate() {
            if slots.is_empty() {
                continue;
            }
            let block_len = source.blocks[block_index].instructions.len();
            let mut pressure = vec![0usize; block_len];
            let mut ordered = slots;
            ordered.sort_unstable_by_key(|&slot| candidates[slot].def_index);
            for slot in ordered {
                let candidate = &candidates[slot];
                let start = candidate.def_index;
                let end = candidate.last_use_index;
                let fits = pressure[start..=end]
                    .iter()
                    .all(|&count| count < MAX_PURE_VEC_LIVE);
                if fits {
                    for count in &mut pressure[start..=end] {
                        *count += 1;
                    }
                    vec_only_values.push(candidate.value);
                }
            }
        }
        vec_only_values.sort_unstable();
        Self {
            keys: Some(reg_keys),
            vec_only_values,
        }
    }

    #[inline]
    fn is_vec_only(&self, value: ValueId) -> bool {
        self.vec_only_values.binary_search(&value).is_ok()
    }
}

fn visit_terminator_live_values(
    terminator: &LegalizedScalarTerminator,
    required_values: &RequiredValues,
    mut visit: impl FnMut(ValueId),
) {
    let visit_successor = |successor: &legalized_operations::LegalizedScalarSuccessor,
                           visit: &mut dyn FnMut(ValueId)| {
        for binding in &successor.bindings {
            if required_values.contains(&binding.parameter) {
                visit(binding.argument);
            }
        }
        for binding in &successor.structural_bindings {
            for index in &binding.indices {
                visit(index.operand.value);
            }
        }
    };
    match terminator {
        LegalizedScalarTerminator::InvokeNoNormal { call, .. } => {
            for argument in &call.arguments {
                if let Some(value) = argument.scalar_source() {
                    visit(value);
                }
                if let legalized_operations::LegalizedScalarArgument::Structural {
                    indices, ..
                } = argument
                {
                    for index in indices {
                        visit(index.operand.value);
                    }
                }
            }
        }
        LegalizedScalarTerminator::ExternalCompletion { arguments, .. } => {
            for argument in arguments {
                visit(argument.source.source_value());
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
        LegalizedScalarTerminator::Jump { successor, .. } => visit_successor(successor, &mut visit),
        LegalizedScalarTerminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            visit(*condition);
            visit_successor(when_true, &mut visit);
            visit_successor(when_false, &mut visit);
        }
        LegalizedScalarTerminator::StructuralCase { cases, indices, .. } => {
            for index in indices {
                visit(index.operand.value);
            }
            for case in cases {
                for binding in &case.structural_bindings {
                    for index in &binding.indices {
                        visit(index.operand.value);
                    }
                }
            }
        }
        LegalizedScalarTerminator::EliminateEmpty { path, .. } => {
            for segment in path {
                if let Some((index, _)) = segment.runtime_index() {
                    visit(index);
                }
            }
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
    scalar_type: ClosedScalarType,
    vec_only: bool,
}

#[derive(Default)]
pub(crate) struct LiveFloatRegisters {
    entries: Vec<LiveFloatRegister>,
}

impl LiveFloatRegisters {
    pub(crate) fn clear(&mut self) {
        self.entries.clear();
    }

    fn lookup(&self, value: ValueId) -> Option<(VirtualRegisterId, ClosedScalarType)> {
        self.entries
            .iter()
            .find(|entry| entry.value == value)
            .map(|entry| (entry.register, entry.scalar_type))
    }

    fn insert(
        &mut self,
        value: ValueId,
        register: VirtualRegisterId,
        scalar_type: ClosedScalarType,
        vec_only: bool,
    ) {
        if !vec_only {
            let shadow_count = self.entries.iter().filter(|entry| !entry.vec_only).count();
            if shadow_count >= MAX_LIVE_GPR_SHADOWS
                && let Some(evict) = self.entries.iter().position(|entry| !entry.vec_only)
            {
                self.entries.remove(evict);
            }
        }
        self.entries.push(LiveFloatRegister {
            value,
            register,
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
    live_floats: &mut LiveFloatRegisters,
    state: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if let Some((vec_reg, existing_type)) = live_floats.lookup(value) {
        if existing_type.as_checking() != expected {
            return Err(SelectedInstructionError::custody());
        }
        return Ok(vec_reg);
    }
    let (_, gpr_reg, _, value_type) = state
        .resolve(value)
        .ok_or(SelectedInstructionError::custody())?;
    if value_type.as_checking() != expected {
        return Err(SelectedInstructionError::custody());
    }
    let vec_reg = alloc_vec_scratch(state, keys.vec128_class, value_type, 1)?;
    state.emit(
        SelectedInstructionKind::PackedFromGpr64ZeroExtend,
        keys.from_gpr64_key,
        &[gpr_reg, vec_reg],
        super::super::value_provenance(value),
    )?;
    live_floats.insert(value, vec_reg, value_type, false);
    Ok(vec_reg)
}

pub(crate) fn emit(
    operation: &LegalizedScalarInstruction,
    plan: &ScalarFloatPlan,
    live_floats: &mut LiveFloatRegisters,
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

    if let Some(reg_keys) = plan.keys
        && let Some(supported) = classify_supported_float_op(operation, state.environment.target())
    {
        let mut vec_operands = Vec::with_capacity(values.len());
        for &value in values {
            vec_operands.push(ensure_vec_operand(
                value,
                operand,
                reg_keys,
                live_floats,
                state,
            )?);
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
                if plan.is_vec_only(result.value) {
                    let dst_vec =
                        state.register(result.value, result.definition_site, result.scalar_type)?;
                    state.registers[dst_vec.0 as usize].class = reg_keys.vec128_class;
                    vec_operands.push(dst_vec);
                    state.emit(kind, key, &vec_operands, provenance)?;
                    live_floats.insert(result.value, dst_vec, result.scalar_type, true);
                    return Ok(None);
                }
                let dst_vec = alloc_vec_scratch(
                    state,
                    reg_keys.vec128_class,
                    result.scalar_type,
                    dst_operand_index,
                )?;
                vec_operands.push(dst_vec);
                state.emit(kind, key, &vec_operands, provenance)?;
                let output =
                    state.register(result.value, result.definition_site, result.scalar_type)?;
                state.emit(
                    SelectedInstructionKind::PackedToGpr64,
                    reg_keys.to_gpr64_key,
                    &[dst_vec, output],
                    super::super::value_provenance(result.value),
                )?;
                live_floats.insert(result.value, dst_vec, result.scalar_type, false);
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
    let keys = &state.constraints.keys;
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

#[cfg(test)]
mod tests {
    use super::*;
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
        op: u64,
        result: LegalizedValueDefinition,
        operation: FloatOp,
        arguments: Vec<ValueId>,
    ) -> LegalizedScalarInstruction {
        LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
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
    fn scalar_float_plan_keeps_intra_segment_intermediates_vec_only_on_aarch64_only() {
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
        let required =
            crate::instruction_selection::selection::value_transport::required_values(&func, &[]);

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
        );
        assert!(arm_plan.keys.is_some());
        assert!(arm_plan.is_vec_only(v_mul));
        assert!(!arm_plan.is_vec_only(v_add));
        assert!(!arm_plan.is_vec_only(v_cmp));

        // Baseline x86-64 must not enable VEX/AVX ScalarFloat*Reg selection.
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
        );
        assert!(x86_plan.keys.is_none());
        assert!(!x86_plan.is_vec_only(v_mul));
    }
}
