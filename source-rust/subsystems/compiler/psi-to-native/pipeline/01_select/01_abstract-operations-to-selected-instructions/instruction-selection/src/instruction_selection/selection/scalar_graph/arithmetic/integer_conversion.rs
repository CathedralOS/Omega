use super::super::{Builder, LegalizedScalarInstructionKind, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use legalized_operations::LegalizedScalarInstruction;
use semantic_vocabulary::ValueId;

/// Tracks results whose 64-bit carrier representation is already held by an
/// existing virtual register (no-op `IntegerWiden` / `IntegerExactCast`,
/// subslice/element-view lengths, and register-fragment scalar field reads)
/// and whose uses never require a distinct `VirtualRegister` identity at
/// ABI, edge, or storage boundaries.
///
/// Aliasing these results directly to their source virtual register avoids
/// emitting `CopyI64` instructions that register allocation cannot coalesce
/// whenever the source and aliased value are live together (for example,
/// `let b: u8 = buf[pos]; let cls = TABLE[b as u64]; if b == ...`, or
/// reading multiple fields from a register-backed record into stores and ALU
/// expressions).
#[derive(Default)]
pub(crate) struct ConversionAliasPlan {
    /// Values that may alias a source virtual register even when its
    /// `VirtualRegister::scalar_type` differs from the result's scalar type.
    aliasable: Vec<ValueId>,
    /// Values that may alias a source virtual register when it has the exact
    /// same `VirtualRegister::scalar_type` and GPR class (admitting stores,
    /// record initializers, and direct call arguments that do not require a
    /// distinct `VirtualRegisterOrigin` identity).
    same_type_aliasable: Vec<ValueId>,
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
                let is_direct_alias_candidate = matches!(
                    &row.kind,
                    LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                        | LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                        if source.path.is_empty()
                ) || matches!(
                    &row.kind,
                    LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                        source,
                        case: None,
                        ..
                    } if source.path.is_empty()
                ) || matches!(
                    &row.kind,
                    LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. }
                        if indices.is_empty()
                );
                if !is_direct_alias_candidate {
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
        let mut same_type_eligible = vec![true; candidates.len()];
        let reject_cross_type = |value: ValueId, eligible: &mut [bool]| {
            if let Ok(slot) = candidates.binary_search(&value) {
                eligible[slot] = false;
            }
        };
        let reject_both = |value: ValueId, eligible: &mut [bool], same_type: &mut [bool]| {
            if let Ok(slot) = candidates.binary_search(&value) {
                eligible[slot] = false;
                same_type[slot] = false;
            }
        };

        for &value in pinned_values {
            reject_both(value, &mut eligible, &mut same_type_eligible);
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
                    // Indexed stores consume runtime index operands safely; the
                    // stored value stays allowed only for exact-type aliases.
                    LegalizedScalarInstructionKind::StructuralScalarFieldStore {
                        value, ..
                    }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { value, .. } => {
                        reject_cross_type(value.value, &mut eligible);
                    }
                    // Scalar stores, aggregate initializers, and direct calls
                    // copy or store the 64-bit GPR carrier without checking
                    // `VirtualRegisterOrigin`, so exact-type aliases are safe
                    // while cross-type aliases stay conservative.
                    LegalizedScalarInstructionKind::Call(_)
                    | LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. } => {
                        instruction.visit_scalar_operands(&mut |v| {
                            reject_cross_type(v, &mut eligible);
                        });
                    }
                    // Every other instruction (normalized foreign calls,
                    // representation views, float conversions, atomics,
                    // interrupt ops, etc.) rejects all aliased scalar operands.
                    _ => {
                        instruction.visit_scalar_operands(&mut |v| {
                            reject_both(v, &mut eligible, &mut same_type_eligible);
                        });
                    }
                }
            }
            super::integer_arithmetic::visit_terminator_values(&block.terminator, &mut |v| {
                reject_both(v, &mut eligible, &mut same_type_eligible);
            });
        }

        let aliasable = candidates
            .iter()
            .copied()
            .zip(eligible)
            .filter_map(|(value, ok)| ok.then_some(value))
            .collect();
        let same_type_aliasable = candidates
            .into_iter()
            .zip(same_type_eligible)
            .filter_map(|(value, ok)| ok.then_some(value))
            .collect();
        Self {
            aliasable,
            same_type_aliasable,
        }
    }

    pub(crate) fn can_alias(&self, value: ValueId) -> bool {
        self.aliasable.binary_search(&value).is_ok()
    }

    pub(crate) fn can_alias_same_type(&self, value: ValueId) -> bool {
        self.same_type_aliasable.binary_search(&value).is_ok()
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

    #[test]
    fn conversion_alias_plan_allows_same_type_fragment_read_into_store_and_rejects_return() {
        use operation_operands::values::AbstractResult;
        use semantic_vocabulary::{PlaceId, StructuralFieldId};
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let b1 = BlockId::new(1).unwrap();
        let src_place = PlaceId::new(1).unwrap();
        let dst_place = PlaceId::new(2).unwrap();
        let v_stored = ValueId::new(1).unwrap();
        let v_returned = ValueId::new(2).unwrap();
        let v_len = ValueId::new(3).unwrap();
        let v_pinned = ValueId::new(4).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let def = |value, node| LegalizedValueDefinition {
            value,
            definition_site: ValueDefinitionSite::Node { block: b1, node },
            scalar_type: ClosedScalarType::Integer(u64_ty),
        };
        let row = |op, result, kind| LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            effect,
            result,
            ownership: Vec::new(),
            work: Vec::new(),
            kind,
        };
        let arg = |place| StructuralArgument {
            place,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };
        let function = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: evaluate_call_plan(
                CallingPolicy::native_for_target(target::NativeTarget::macos_arm64()),
                &CallSignature {
                    parameters: Vec::new(),
                    result: Some(ValueShape::integer(8, 8)),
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
                    // Fragment read stored to a structural field: allowed only for same-type alias.
                    row(
                        1,
                        Some(def(v_stored, 0)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(src_place),
                            case: None,
                            field: StructuralFieldId::new(1).unwrap(),
                        },
                    ),
                    row(
                        2,
                        None,
                        Kind::PrimitiveLocalStore {
                            destination: dst_place,
                            value: AbstractResult {
                                value: v_stored,
                                scalar_type: ClosedScalarType::Integer(u64_ty).as_checking(),
                            },
                        },
                    ),
                    // ElementViewLength stored to a primitive local: allowed for same-type alias.
                    row(
                        3,
                        Some(def(v_len, 1)),
                        Kind::ElementViewLength {
                            source: arg(src_place),
                            indices: Vec::new(),
                            length_byte_offset: 8,
                        },
                    ),
                    row(
                        4,
                        None,
                        Kind::PrimitiveLocalStore {
                            destination: dst_place,
                            value: AbstractResult {
                                value: v_len,
                                scalar_type: ClosedScalarType::Integer(u64_ty).as_checking(),
                            },
                        },
                    ),
                    // Fragment read pinned by inline asm: must reject both alias modes.
                    row(
                        5,
                        Some(def(v_pinned, 2)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(src_place),
                            case: None,
                            field: StructuralFieldId::new(2).unwrap(),
                        },
                    ),
                    // Fragment read returned directly: must reject both alias modes.
                    row(
                        6,
                        Some(def(v_returned, 3)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(src_place),
                            case: None,
                            field: StructuralFieldId::new(3).unwrap(),
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    effect,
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
            &[v_pinned],
        );
        let plan = ConversionAliasPlan::analyze(&function, &[v_pinned], &required);
        assert!(plan.can_alias_same_type(v_stored));
        assert!(!plan.can_alias(v_stored));
        assert!(plan.can_alias_same_type(v_len));
        assert!(!plan.can_alias(v_len));
        assert!(!plan.can_alias_same_type(v_pinned));
        assert!(!plan.can_alias_same_type(v_returned));
    }
}
