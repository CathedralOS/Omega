use super::super::{Builder, LegalizedScalarInstructionKind, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use legalized_operations::LegalizedScalarInstruction;
use semantic_vocabulary::ValueId;

/// Tracks `IntegerWiden` and `IntegerExactCast` results whose 64-bit carrier
/// representation is already identical to their source operand and whose uses
/// never require a distinct `VirtualRegister::scalar_type` at ABI, edge, or
/// storage boundaries.
///
/// Aliasing these results directly to their source virtual register avoids
/// emitting `CopyI64` instructions that register allocation cannot coalesce
/// whenever the source and widened value are live together (for example,
/// `let b: u8 = buf[pos]; let cls = TABLE[b as u64]; if b == ...`).
#[derive(Default)]
pub(crate) struct ConversionAliasPlan {
    aliasable: Vec<ValueId>,
}

impl ConversionAliasPlan {
    pub(crate) fn analyze(
        source: &legalized_operations::LegalizedScalarFunction,
        pinned_values: &[ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
    ) -> Self {
        let mut candidates = Vec::new();
        for block in &source.blocks {
            for row in &block.instructions {
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    row,
                    required_values,
                ) {
                    continue;
                }
                if !row.ownership.is_empty() {
                    continue;
                }
                let Some(result) = row.result else {
                    continue;
                };
                let is_subslice_length = matches!(
                    &row.kind,
                    LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                        if source.path.is_empty()
                );
                if !is_subslice_length {
                    if !matches!(
                        row.kind,
                        LegalizedScalarInstructionKind::IntegerWiden { .. }
                            | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    ) {
                        continue;
                    }
                    if super::conversion_policy::normalization(&row.kind, result.scalar_type)
                        != Some(selected_instructions::SelectedInstructionKind::CopyI64)
                    {
                        continue;
                    }
                }
                candidates.push(result.value);
            }
        }
        if candidates.is_empty() {
            return Self::default();
        }
        candidates.sort_unstable();
        candidates.dedup();

        let mut eligible = vec![true; candidates.len()];
        let mut reject = |value: ValueId| {
            if let Ok(slot) = candidates.binary_search(&value) {
                eligible[slot] = false;
            }
        };

        for &value in pinned_values {
            reject(value);
        }
        for block in &source.blocks {
            for instruction in &block.instructions {
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    instruction,
                    required_values,
                ) {
                    continue;
                }
                match &instruction.kind {
                    // Pure scalar ALU, bitwise, shift, compare, and widen/cast
                    // consumers read the normalized 64-bit carrier without
                    // requiring `VirtualRegister::scalar_type` equality.
                    LegalizedScalarInstructionKind::Compare { .. }
                    | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    // Indexed read instructions consume scalar operands only as
                    // runtime address indices / bounds.
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewRead { .. } => {}
                    // Indexed stores may consume runtime index operands safely,
                    // while the stored value operand itself stays conservative.
                    LegalizedScalarInstructionKind::StructuralScalarFieldStore {
                        value, ..
                    }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { value, .. } => {
                        reject(value.value);
                    }
                    // Every other instruction (calls, foreign calls, primitive
                    // local writes, representation views, float conversions,
                    // atomics, etc.) rejects aliased scalar operands.
                    _ => {
                        instruction.visit_scalar_operands(&mut reject);
                    }
                }
            }
            super::integer_arithmetic::visit_terminator_values(&block.terminator, &mut reject);
        }

        let aliasable = candidates
            .into_iter()
            .zip(eligible)
            .filter_map(|(value, ok)| ok.then_some(value))
            .collect();
        Self { aliasable }
    }

    pub(crate) fn can_alias(&self, value: ValueId) -> bool {
        self.aliasable.binary_search(&value).is_ok()
    }
}

pub(crate) fn emit(
    _source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
    function: usize,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let result = operation.result.as_ref().ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let constraints = builder.constraints;
    let (operand, source_type) = match &operation.kind {
        LegalizedScalarInstructionKind::IntegerWiden {
            operand,
            source_type,
        }
        | LegalizedScalarInstructionKind::IntegerExactCast {
            operand,
            source_type,
            ..
        } => (
            operand,
            semantic_vocabulary::ClosedScalarType::Integer(*source_type),
        ),
        LegalizedScalarInstructionKind::ScalarRepresentationView {
            operand,
            source_type,
        } => (operand, *source_type),
        _ => return Err(invalid()),
    };
    let (_, input, _, actual_type) = builder.resolve(*operand).ok_or_else(invalid)?;
    if actual_type != source_type {
        return Err(invalid());
    }
    let normalization = super::conversion_policy::normalization(&operation.kind, scalar_type)
        .ok_or_else(invalid)?;
    if normalization == selected_instructions::SelectedInstructionKind::CopyI64
        && builder.conversion_alias_plan.can_alias(result.value)
    {
        builder
            .pending_provenance
            .operations
            .push(operation.operation);
        builder
            .pending_provenance
            .work
            .extend(operation.work.iter().copied());
        return Ok(input);
    }
    let output = builder.register(result.value, result.definition_site, scalar_type)?;
    builder.emit(
        normalization,
        crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
            normalization,
            &constraints.keys,
        ),
        &[input, output],
        operation_provenance(operation, vec![*operand, result.value]),
    )?;
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::ConversionAliasPlan;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerValue, MachineId,
        OperationId, ValueId,
    };
    use target::NativeTarget;

    #[test]
    fn conversion_alias_plan_allows_pure_scalar_uses_and_rejects_return_boundary() {
        let u8_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let v_src = ValueId::new(1).unwrap();
        let v_aliased = ValueId::new(2).unwrap();
        let v_returned = ValueId::new(3).unwrap();
        let v_sum = ValueId::new(4).unwrap();
        let def = |value, node, ty| LegalizedValueDefinition {
            value,
            definition_site: ValueDefinitionSite::Node { block: b1, node },
            scalar_type: ClosedScalarType::Integer(ty),
        };
        let row = |op, result, kind| LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            effect: EffectLink {
                input: op,
                output: op + 1,
            },
            result,
            ownership: Vec::new(),
            work: Vec::new(),
            kind,
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(NativeTarget::host()),
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(8, 8)),
            },
        )
        .unwrap();
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: Vec::new(),
            entry_block: b1,
            structural: None,
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions: vec![
                    row(
                        1,
                        Some(def(v_src, 1, u8_ty)),
                        Kind::Constant(IntegerValue::Unsigned(7)),
                    ),
                    // Widened only for pure wrapping add -> aliasable.
                    row(
                        2,
                        Some(def(v_aliased, 2, u64_ty)),
                        Kind::IntegerWiden {
                            operand: v_src,
                            source_type: u8_ty,
                        },
                    ),
                    row(
                        3,
                        Some(def(v_sum, 3, u64_ty)),
                        Kind::WrappingAdd {
                            left: v_aliased,
                            right: v_aliased,
                        },
                    ),
                    // Widened and directly returned -> must NOT alias (return contract checks scalar_type).
                    row(
                        4,
                        Some(def(v_returned, 4, u64_ty)),
                        Kind::IntegerWiden {
                            operand: v_src,
                            source_type: u8_ty,
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    effect: EffectLink {
                        input: 5,
                        output: 6,
                    },
                    value: LegalizedScalarReturnValue::Value {
                        value: v_returned,
                        scalar_type: ClosedScalarType::Integer(u64_ty),
                    },
                    ownership: Vec::new(),
                    work: Vec::new(),
                }),
            }],
        };
        let required = crate::instruction_selection::selection::value_transport::required_values(
            &function,
            &[v_sum],
        );
        let plan = ConversionAliasPlan::analyze(&function, &[], &required);
        assert!(plan.can_alias(v_aliased));
        assert!(!plan.can_alias(v_returned));
    }

    #[test]
    fn conversion_alias_plan_allows_subslice_byte_sequence_length_for_reads() {
        use legalized_operations::{
            LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
            LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn,
            LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedValueDefinition,
        };
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use semantic_vocabulary::{
            BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, MachineId,
            ObligationId, OperationId, PlaceId, ValueId,
        };
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let u8_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let v_len = ValueId::new(1).unwrap();
        let v_idx = ValueId::new(2).unwrap();
        let v_byte = ValueId::new(3).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: calling_conventions::evaluate_call_plan(
                calling_conventions::CallingPolicy::native_for_target(
                    target::NativeTarget::macos_arm64(),
                ),
                &calling_conventions::CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            parameters: Vec::new(),
            entry_block: b1,
            structural: None,
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: v_len,
                            definition_site: ValueDefinitionSite::Node { block: b1, node: 0 },
                            scalar_type: ClosedScalarType::Integer(u64_ty),
                        }),
                        kind: Kind::ByteSequenceLength {
                            source: StructuralArgument {
                                place,
                                path: Vec::new(),
                                access: StructuralAccess::SharedBorrow,
                            },
                            indices: Vec::new(),
                            length_byte_offset: 8,
                        },
                        work: Vec::new(),
                        effect,
                        ownership: Vec::new(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(2).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: v_byte,
                            definition_site: ValueDefinitionSite::Node { block: b1, node: 1 },
                            scalar_type: ClosedScalarType::Integer(u8_ty),
                        }),
                        kind: Kind::ByteSequenceRead {
                            source: StructuralArgument {
                                place,
                                path: Vec::new(),
                                access: StructuralAccess::SharedBorrow,
                            },
                            indices: Vec::new(),
                            index: v_idx,
                            length: v_len,
                            obligation: ObligationId::new(1).unwrap(),
                            accepted_fact:
                                optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                    [1; 32],
                                ),
                        },
                        work: Vec::new(),
                        effect,
                        ownership: Vec::new(),
                    },
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    effect,
                    value: LegalizedScalarReturnValue::Unit,
                    ownership: Vec::new(),
                    work: Vec::new(),
                }),
            }],
        };
        let required = crate::instruction_selection::selection::value_transport::required_values(
            &function,
            &[],
        );
        let plan = ConversionAliasPlan::analyze(&function, &[], &required);
        assert!(plan.can_alias(v_len));
    }
}
