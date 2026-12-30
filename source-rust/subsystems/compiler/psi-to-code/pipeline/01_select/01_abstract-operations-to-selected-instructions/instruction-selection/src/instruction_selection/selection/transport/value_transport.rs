// Computes backward scalar value demand over a legalized function so dead pure
// scalars, decided range comparisons, and identity bitwise ops can be skipped
// during instruction selection.

use crate::instruction_selection::selection::scalar_graph::{
    arithmetic::scoped_ranges::ScopedValueRanges,
    structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
};
use legalized_operations::{
    LegalizedScalarInstructionKind, LegalizedScalarReturnValue,
    LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::{ClosedScalarType, ValueId};

const DENSE_VALUE_LIMIT: u64 = 65_536;

#[derive(Default)]
pub(crate) struct RequiredValues {
    words: Vec<u64>,        // Dense bitset for ValueIds below `DENSE_VALUE_LIMIT`.
    overflow: Vec<ValueId>, // Sorted fallback list for ValueIds >= `DENSE_VALUE_LIMIT`.
    bitwise_sources: Vec<(ValueId, ValueId)>, // Sorted `(result, unchanged_source)` pairs where range analysis proved a bitwise op is an identity.
}

impl RequiredValues {
    #[inline]
    pub(crate) fn bitwise_source(&self, result: ValueId) -> Option<ValueId> {
        if self.bitwise_sources.is_empty() {
            return None;
        }
        let index = self
            .bitwise_sources
            .binary_search_by_key(&result, |&(value, _)| value)
            .ok()?;
        Some(self.bitwise_sources[index].1)
    }

    #[inline]
    pub(crate) fn contains(&self, value: &ValueId) -> bool {
        if value.get() < DENSE_VALUE_LIMIT {
            let index = value.get() as usize;
            let word = index >> 6;
            self.words
                .get(word)
                .is_some_and(|bits| (bits & (1u64 << (index & 63))) != 0)
        } else {
            self.overflow.binary_search(value).is_ok()
        }
    }

    #[inline]
    fn insert(&mut self, value: ValueId) -> bool {
        if value.get() < DENSE_VALUE_LIMIT {
            let index = value.get() as usize;
            let word = index >> 6;
            if word >= self.words.len() {
                self.words.resize(word + 1, 0);
            }
            let mask = 1u64 << (index & 63);
            let slot = &mut self.words[word];
            if (*slot & mask) != 0 {
                return false;
            }
            *slot |= mask;
            true
        } else {
            match self.overflow.binary_search(&value) {
                Ok(_) => false,
                Err(position) => {
                    self.overflow.insert(position, value);
                    true
                }
            }
        }
    }
}

/// Pure, non-trapping, zero-ownership scalar instructions that fit in a normal
/// scalar register. When their single result value is never demanded by a live
/// root, skipping them preserves observable execution while allowing upstream
/// comparisons to fuse into conditional branches.
pub(crate) fn is_elidable_pure_scalar<'row>(
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
) -> bool {
    let instruction = instruction.into();
    if !instruction.ownership.is_empty() {
        return false;
    }
    let Some(result) = instruction.result else {
        return false;
    };
    if matches!(result.scalar_type, ClosedScalarType::Integer(integer) if integer.bits() > 64) {
        return false;
    }
    matches!(
        *instruction.kind(),
        LegalizedScalarInstructionKind::BooleanNot { .. }
            | LegalizedScalarInstructionKind::Compare { .. }
            | LegalizedScalarInstructionKind::Constant(_)
            | LegalizedScalarInstructionKind::BitwiseAnd { .. }
            | LegalizedScalarInstructionKind::BitwiseOr { .. }
            | LegalizedScalarInstructionKind::BitwiseXor { .. }
            | LegalizedScalarInstructionKind::BitwiseNot { .. }
            | LegalizedScalarInstructionKind::BitOp { .. }
            | LegalizedScalarInstructionKind::WrappingAdd { .. }
            | LegalizedScalarInstructionKind::WrappingSubtract { .. }
            | LegalizedScalarInstructionKind::WrappingMultiply { .. }
            | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
            | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
            | LegalizedScalarInstructionKind::SaturatingBinary { .. }
            | LegalizedScalarInstructionKind::IntegerWiden { .. }
            | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
    )
}

#[inline]
pub(crate) fn is_dead_elidable_scalar_with<'row>(
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    is_required: impl Fn(ValueId) -> bool,
) -> bool {
    let instruction = instruction.into();
    is_elidable_pure_scalar(instruction)
        && instruction
            .result
            .is_some_and(|result| !is_required(result.value))
}

#[inline]
pub(crate) fn is_dead_elidable_scalar<'row>(
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    required: &RequiredValues,
) -> bool {
    let instruction = instruction.into();
    is_dead_elidable_scalar_with(instruction, |value| required.contains(&value))
}

pub(crate) fn is_pooled_scalar_array<'row>(
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
) -> bool {
    let instruction = instruction.into();
    matches!(
        *instruction.kind(),
        LegalizedScalarInstructionKind::EstablishScalarArray { .. }
            | LegalizedScalarInstructionKind::EstablishRecord { .. }
            | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
    ) && publication.is_some_and(|pub_fn| pub_fn.byte_literal(instruction.operation).is_some())
}

/// Proofs and policy used when tracing live operands of one function.
pub(crate) struct DemandInputs<'a> {
    pub(crate) publication: Option<&'a target_vocabulary::NativeFunctionPublication>,
    pub(crate) byte_slice_aliases: Option<&'a ByteSliceArrayAliasPlan>,
    pub(crate) ranges: Option<&'a ScopedValueRanges>,
    pub(crate) allow_scalar_cleanup: bool,
}

#[cfg(test)]
impl Default for DemandInputs<'_> {
    fn default() -> Self {
        Self {
            publication: None,
            byte_slice_aliases: None,
            ranges: None,
            allow_scalar_cleanup: true,
        }
    }
}

#[derive(Default)]
struct Worklist {
    required: RequiredValues,
    pending: Vec<ValueId>,
}

impl Worklist {
    // Mark on enqueue, including pinned and effectful roots. A value can
    // occupy at most one slot even with repeated uses or cyclic bindings.
    fn enqueue(&mut self, value: ValueId) {
        if self.required.insert(value) {
            self.pending.push(value);
        }
    }

    fn propagate(mut self, mut incoming: Vec<(ValueId, ValueId)>) -> RequiredValues {
        if self.pending.is_empty() || incoming.is_empty() {
            return self.required;
        }
        if !incoming.is_sorted_by_key(|&(value, _)| value) {
            incoming.sort_unstable_by_key(|&(value, _)| value);
        }
        while let Some(value) = self.pending.pop() {
            let start = incoming.partition_point(|&(result, _)| result < value);
            for &(_, operand) in incoming[start..]
                .iter()
                .take_while(|(result, _)| *result == value)
            {
                self.enqueue(operand);
            }
        }
        self.required
    }
}

impl Extend<ValueId> for Worklist {
    fn extend<T: IntoIterator<Item = ValueId>>(&mut self, values: T) {
        for value in values {
            self.enqueue(value);
        }
    }
}

pub(crate) fn required_values(
    function: &legalized_operations::native_geometry::NativeBody<'_>,
    pinned: &[ValueId],
    inputs: DemandInputs<'_>,
) -> RequiredValues {
    let DemandInputs {
        publication,
        byte_slice_aliases,
        ranges,
        allow_scalar_cleanup,
    } = inputs;
    let mut roots = Worklist::default();
    roots.extend(pinned.iter().copied());
    let mut incoming: Vec<(ValueId, ValueId)> = Vec::new();
    for block in &function.blocks {
        // A cleanup edge can require a real comparison. Boolean comparisons
        // may also turn into branch polarity changes that still use an input.
        let can_fold = block.terminator.cleanup_calls().next().is_none();
        for instruction in block.instructions.iter() {
            if is_pooled_scalar_array(instruction, publication)
                || byte_slice_aliases
                    .is_some_and(|plan| plan.is_aliased_array(instruction.operation))
            {
                continue;
            }
            let elidable_pure_scalar = allow_scalar_cleanup && is_elidable_pure_scalar(instruction);
            if (elidable_pure_scalar
                || byte_slice_aliases
                    .is_some_and(|plan| plan.is_elidable_read(instruction.operation)))
                && let Some(result) = instruction.result
            {
                // A constant result has no runtime dependencies. Keep walking
                // every other use, including pinned and effectful producers.
                if allow_scalar_cleanup
                    && can_fold
                    && matches!(
                        *instruction.kind(),
                        LegalizedScalarInstructionKind::Compare {
                            operand_type: ClosedScalarType::Integer(_),
                            right_operand_type: ClosedScalarType::Integer(_),
                            ..
                        }
                    )
                    && ranges.is_some_and(|ranges| {
                        ranges
                            .decided_comparison(&instruction.kind(), instruction.result)
                            .is_some()
                    })
                {
                    continue;
                }
                if allow_scalar_cleanup
                    && let Some(source) =
                        ranges.and_then(|ranges| ranges.unchanged_bitwise_operand(instruction))
                {
                    roots.required.bitwise_sources.push((result.value, source));
                    incoming.push((result.value, source));
                    continue;
                }
                instruction.visit_scalar_operands(|value| incoming.push((result.value, value)));
            } else {
                if !allow_scalar_cleanup
                    && is_elidable_pure_scalar(instruction)
                    && let Some(result) = instruction.result
                {
                    roots.enqueue(result.value);
                }
                instruction.visit_scalar_operands(|value| roots.enqueue(value));
            }
        }
        let mut bind =
            |successor: &legalized_operations::LegalizedScalarSuccessor, roots: &mut Worklist| {
                roots.extend(
                    successor.structural_bindings.iter().flat_map(|binding| {
                        binding.indices.iter().map(|index| index.operand.value)
                    }),
                );
                for binding in &successor.bindings {
                    incoming.push((binding.parameter, binding.argument));
                }
            };
        let record_call = |call: &legalized_operations::LegalizedScalarCall,
                           roots: &mut Worklist| {
            if let Some(selector) = call.target.selector() {
                roots.enqueue(selector);
            }
            for argument in call.arguments.iter() {
                if let Some(value) = argument.scalar_source() {
                    roots.enqueue(value);
                }
                if let legalized_operations::LegalizedScalarArgument::Structural {
                    indices, ..
                } = argument
                {
                    roots.extend(indices.iter().map(|index| index.operand.value));
                }
            }
        };
        for (_, call) in block.terminator.cleanup_calls() {
            record_call(call, &mut roots);
        }
        match &block.terminator {
            Terminator::InvokeNoNormal { call, .. } => {
                record_call(call, &mut roots);
            }
            Terminator::ExternalCompletion {
                arguments,
                structural_arguments,
                ..
            } => {
                roots.extend(
                    arguments
                        .iter()
                        .map(|argument| argument.source.source_value()),
                );
                roots.extend(
                    structural_arguments
                        .iter()
                        .flat_map(|argument| &argument.path)
                        .filter_map(|segment| segment.runtime_index().map(|(index, _)| index)),
                );
            }
            Terminator::Return(returned) | Terminator::ReturnCleanup { returned, .. } => {
                if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                    roots.enqueue(value);
                }
            }
            Terminator::Jump { successor, .. } => bind(successor, &mut roots),
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                roots.enqueue(*condition);
                bind(when_true, &mut roots);
                bind(when_false, &mut roots);
            }
            Terminator::StructuralCase { cases, indices, .. } => {
                roots.extend(indices.iter().map(|index| index.operand.value));
                roots.extend(
                    cases
                        .iter()
                        .flat_map(|case| case.structural_bindings.iter())
                        .flat_map(|binding| {
                            binding.indices.iter().map(|index| index.operand.value)
                        }),
                );
            }
            Terminator::EliminateEmpty { path, .. } => {
                roots.extend(
                    path.iter()
                        .filter_map(|segment| segment.runtime_index().map(|(index, _)| index)),
                );
            }
            Terminator::Crash { .. } => {}
            Terminator::PrivilegeExit {
                operands,
                restored_registers,
                ..
            } => {
                roots.extend(operands.iter().copied());
                if let Some(regs) = restored_registers {
                    roots.extend(regs.indices.iter().map(|index| index.operand.value));
                }
            }
        }
    }
    let bitwise_sources = &mut roots.required.bitwise_sources;
    if !bitwise_sources.is_sorted_by_key(|&(value, _)| value) {
        bitwise_sources.sort_unstable_by_key(|&(value, _)| value);
    }
    roots.propagate(incoming)
}

#[cfg(test)]
mod tests {
    use super::required_values;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::{
        BlockId, CallableContractId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign,
        IntegerValue, MachineId, OperationId, ValueId,
    };
    use target_vocabulary::{CallSiteOwner, NativeCallOrigin, NativeCallTarget};

    #[test]
    fn demand_marks_each_value_once_across_dense_and_sparse_cycles() {
        let low = ValueId::new(7).unwrap();
        let high = ValueId::new((1u64 << 32) + 7).unwrap();
        let last_dense = ValueId::new(super::DENSE_VALUE_LIMIT - 1).unwrap();
        let sparse = ValueId::new(super::DENSE_VALUE_LIMIT).unwrap();
        let dead = ValueId::new(8).unwrap();

        let mut roots = super::Worklist::default();
        roots.extend([high, high, low, low, high]);
        assert_eq!(roots.pending, [high, low]);
        assert_eq!(roots.required.words.len(), 1);
        let required = roots.propagate(vec![
            (sparse, last_dense),
            (high, sparse),
            (dead, high),
            (low, sparse),
            (high, sparse),
            (last_dense, high),
        ]);
        for value in [low, high, last_dense, sparse] {
            assert!(required.contains(&value));
        }
        assert!(!required.contains(&dead));
    }

    fn u64_ty() -> ClosedScalarType {
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn const_inst(operation_id: u64, value_id: u64, immediate: u128) -> LegalizedScalarInstruction {
        LegalizedScalarInstruction {
            operation: OperationId::new(operation_id).unwrap(),
            result: Some(LegalizedValueDefinition {
                value: ValueId::new(value_id).unwrap(),
                scalar_type: u64_ty(),
                definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: operation_id as u32,
                },
            }),
            kind: LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(immediate)),
            work: Vec::new().into(),
            effect: EffectLink {
                input: operation_id,
                output: operation_id + 1,
            },
            ownership: Vec::new().into(),
        }
    }

    fn mk_call(target: NativeCallTarget, argument: Option<ValueId>) -> LegalizedScalarCall {
        let shape = calling_conventions::ValueShape::for_closed_scalar(u64_ty()).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::Aapcs64,
            &CallSignature {
                parameters: if argument.is_some() {
                    vec![shape]
                } else {
                    Vec::new()
                },
                result: None,
            },
        )
        .unwrap();
        let placement = call_plan.parameters.first().cloned();
        LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            source: NativeCallOrigin::Authored,
            target,
            call_plan,
            arguments: argument
                .into_iter()
                .map(|value| LegalizedScalarArgument::Scalar {
                    source: operation_operands::values::AbstractResult {
                        value,
                        scalar_type: u64_ty().into(),
                    },
                    placement: placement.clone().unwrap(),
                })
                .collect(),
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: std::sync::Arc::from([]),
            crash_continuations: std::sync::Arc::from([]),
        }
    }

    fn mk_function(
        instructions: Vec<LegalizedScalarInstruction>,
        terminator: LegalizedScalarTerminator,
    ) -> crate::test_support::fixtures::FunctionFixture {
        let call_plan = evaluate_call_plan(
            CallingPolicy::Aapcs64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            structural: None,
            entry_block: BlockId::new(1).unwrap(),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions,
                terminator,
            }],
        }
    }

    #[test]
    fn required_values_tracks_invoke_callable_selector_and_cleanup_call_operands() {
        let selector_val = ValueId::new(1).unwrap();
        let dead_val = ValueId::new(2).unwrap();
        let invoke_fn = mk_function(
            vec![const_inst(1, 1, 7), const_inst(2, 2, 99)],
            LegalizedScalarTerminator::InvokeNoNormal {
                psi_edge: EdgeId::new(1).unwrap(),
                call: std::sync::Arc::new(mk_call(
                    NativeCallTarget::Callable {
                        callee: selector_val,
                        contract: CallableContractId::new(1).unwrap(),
                    },
                    None,
                )),
                declared_result: operation_operands::values::AbstractFunctionResult::Unit,
                work: Vec::new().into(),
                effect: EffectLink {
                    input: 3,
                    output: 4,
                },
                ownership: Vec::new().into(),
            },
        );
        let invoke_req = required_values(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(invoke_fn.clone()),
            ),
            &[],
            Default::default(),
        );
        assert!(
            invoke_req.contains(&selector_val),
            "InvokeNoNormal callable selector must be demanded as a live value"
        );
        assert!(
            !invoke_req.contains(&dead_val),
            "unused pure constant should remain unrequired"
        );

        let cleanup_argument = ValueId::new(3).unwrap();
        let cleanup_selector = ValueId::new(4).unwrap();
        let cleanup_fn = mk_function(
            vec![
                const_inst(1, 3, 42),
                const_inst(2, 4, 8),
                const_inst(3, 2, 99),
            ],
            LegalizedScalarTerminator::ReturnCleanup {
                returned: LegalizedScalarReturn {
                    edge: EdgeId::new(2).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 4,
                        output: 5,
                    },
                    ownership: Vec::new().into(),
                },
                calls: vec![(
                    CallSiteOwner::CleanupAction {
                        edge: EdgeId::new(2).unwrap(),
                        action_ordinal: 0,
                    },
                    mk_call(
                        NativeCallTarget::Callable {
                            callee: cleanup_selector,
                            contract: CallableContractId::new(2).unwrap(),
                        },
                        Some(cleanup_argument),
                    ),
                )]
                .into(),
            },
        );
        let cleanup_req = required_values(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(cleanup_fn.clone()),
            ),
            &[],
            Default::default(),
        );
        assert!(
            cleanup_req.contains(&cleanup_argument),
            "ReturnCleanup cleanup-call scalar argument must be demanded"
        );
        assert!(
            cleanup_req.contains(&cleanup_selector),
            "ReturnCleanup cleanup-call callable selector must be demanded"
        );
        assert!(
            !cleanup_req.contains(&dead_val),
            "unused pure constant should remain unrequired"
        );
    }
}
