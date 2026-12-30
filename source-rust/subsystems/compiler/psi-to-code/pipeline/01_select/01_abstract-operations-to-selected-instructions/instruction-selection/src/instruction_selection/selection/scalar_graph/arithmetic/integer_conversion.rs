// Zero-copy conversion aliasing analysis (`ConversionAliasPlan`) and single-register conversion emission.

use super::super::{Builder, LegalizedScalarInstructionKind, VirtualRegisterId};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use semantic_vocabulary::ValueId;

const ALIAS_SAME_TYPE_BIT: u8 = 1;
const ALIAS_CROSS_TYPE_BIT: u8 = 2;
const ALIAS_BOTH_BITS: u8 = ALIAS_SAME_TYPE_BIT | ALIAS_CROSS_TYPE_BIT;
const VALUES_PER_BYTE: usize = 4;
const DENSE_ALIAS_LIMIT: usize = 65_536;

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
    /// Four two-bit permissions per byte. Value 1 occupies the low two bits.
    states: Vec<u8>, // Dense prefix: bit 0 = same-type alias, bit 1 = cross-type alias.
    overflow: Vec<(ValueId, u8)>, // Sorted fallback for ValueIds past the dense prefix limit.
}

fn dense_position(value: ValueId, byte_count: usize) -> Option<(usize, u32)> {
    let offset = value.get() - 1;
    let byte = offset / VALUES_PER_BYTE as u64;
    (byte < byte_count as u64)
        .then_some((byte as usize, (offset % VALUES_PER_BYTE as u64) as u32 * 2))
}

impl ConversionAliasPlan {
    #[inline]
    fn overflow_slot(&self, value: ValueId) -> Option<usize> {
        self.overflow
            .binary_search_by_key(&value, |&(identity, _)| identity)
            .ok()
    }

    #[inline]
    fn reject(&mut self, value: ValueId, bits: u8) -> bool {
        let (state, mask) = if let Some((byte, shift)) = dense_position(value, self.states.len()) {
            (&mut self.states[byte], bits << shift)
        } else if let Some(slot) = self.overflow_slot(value) {
            (&mut self.overflow[slot].1, bits)
        } else {
            return false;
        };
        let changed = *state & mask != 0;
        *state &= !mask;
        changed
    }

    #[inline]
    fn reject_cross_type(&mut self, value: ValueId) {
        self.reject(value, ALIAS_CROSS_TYPE_BIT);
    }

    #[inline]
    fn reject_both(&mut self, value: ValueId) -> bool {
        self.reject(value, ALIAS_BOTH_BITS)
    }

    pub(crate) fn analyze(
        source: &legalized_operations::native_geometry::NativeBody<'_>,
        pinned_values: &[ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
    ) -> Self {
        // Allow up to eight dense values per instruction, as in ValueSlots.
        // A sparse result ID in a small function must not size the entire table.
        let instruction_count: usize = source
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let byte_limit =
            instruction_count.saturating_mul(8).min(DENSE_ALIAS_LIMIT) / VALUES_PER_BYTE;
        let mut plan = Self::default();
        let mut remaining_aliasable: usize = 0;
        let mut direct_identity_candidates: Vec<ValueId> = Vec::new();
        for block in &source.blocks {
            for row in block.instructions.iter() {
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
                let Some(kind) = row.structural() else {
                    continue;
                };
                let is_field_read_candidate = matches!(
                    kind,
                    LegalizedScalarInstructionKind::StructuralScalarFieldRead {
                        source,
                        case: None,
                        ..
                    } if source.path.is_empty()
                ) || matches!(
                    kind,
                    LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. }
                        if indices.is_empty()
                );
                let is_direct_alias_candidate = is_field_read_candidate
                    || matches!(
                        kind,
                        LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                            | LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                            if source.path.is_empty()
                    );
                if !is_direct_alias_candidate {
                    if !matches!(
                        kind,
                        LegalizedScalarInstructionKind::IntegerWiden { .. }
                            | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    ) {
                        continue;
                    }
                    if super::conversion_policy::normalization(kind, result.scalar_type)
                        != Some(selected_instructions::SelectedInstructionKind::CopyI64)
                    {
                        continue;
                    }
                }
                if is_direct_alias_candidate {
                    direct_identity_candidates.push(result.value);
                }
                if let Some((byte, shift)) = dense_position(result.value, byte_limit) {
                    if byte >= plan.states.len() {
                        plan.states.resize(byte + 1, 0);
                    }
                    let mask = ALIAS_BOTH_BITS << shift;
                    if plan.states[byte] & mask == 0 {
                        remaining_aliasable += 1;
                    }
                    plan.states[byte] |= mask;
                } else {
                    plan.overflow.push((result.value, ALIAS_BOTH_BITS));
                }
            }
        }
        if !direct_identity_candidates.is_empty() {
            if !direct_identity_candidates.is_sorted() {
                direct_identity_candidates.sort_unstable();
            }
            direct_identity_candidates.dedup();
        }
        if !plan.overflow.is_empty() {
            if !plan.overflow.is_sorted_by_key(|(value, _)| *value) {
                plan.overflow.sort_unstable_by_key(|(value, _)| *value);
            }
            plan.overflow.dedup_by_key(|(value, _)| *value);
            remaining_aliasable += plan.overflow.len();
        }
        if remaining_aliasable == 0 {
            return plan;
        }

        for &value in pinned_values {
            if plan.reject_both(value) {
                remaining_aliasable -= 1;
                if remaining_aliasable == 0 {
                    return plan;
                }
            }
        }
        for block in &source.blocks {
            for instruction in block.instructions.iter() {
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    instruction,
                    required_values,
                ) {
                    continue;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
                match &*instruction.kind() {
                    // Exact arithmetic and backed-fact wrapping div/rem require
                    // operand ValueId identity in fact_transport verification.
                    // Direct fragment field reads and subslice/element-view
                    // lengths (whose view length register may be a temporary
                    // without a source ValueId) must retain their own register
                    // identity when feeding exact operations.
                    LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. } => {
                        if !direct_identity_candidates.is_empty() {
                            instruction.visit_scalar_operands(&mut |value| {
                                if direct_identity_candidates.binary_search(&value).is_ok()
                                    && plan.reject_both(value)
                                {
                                    remaining_aliasable -= 1;
                                }
                            });
                            if remaining_aliasable == 0 {
                                return plan;
                            }
                        }
                    }
                    // Pure scalar ALU, bitwise, shift, compare, and widen/cast
                    // consumers read the normalized 64-bit carrier without
                    // requiring `VirtualRegister::scalar_type` equality.
                    LegalizedScalarInstructionKind::Compare { .. }
                    | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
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
                        plan.reject_cross_type(value.value);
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
                        instruction.visit_scalar_operands(&mut |value| {
                            plan.reject_cross_type(value);
                        });
                    }
                    // Every other instruction (normalized foreign calls,
                    // representation views, float conversions, atomics,
                    // interrupt ops, etc.) rejects all aliased scalar operands.
                    _ => {
                        instruction.visit_scalar_operands(&mut |value| {
                            if plan.reject_both(value) {
                                remaining_aliasable -= 1;
                            }
                        });
                        if remaining_aliasable == 0 {
                            return plan;
                        }
                    }
                }
            }
            super::integer_arithmetic::visit_terminator_values(&block.terminator, &mut |value| {
                if plan.reject_both(value) {
                    remaining_aliasable -= 1;
                }
            });
            if remaining_aliasable == 0 {
                return plan;
            }
        }
        plan
    }

    #[inline]
    fn state(&self, value: ValueId) -> u8 {
        if let Some((byte, shift)) = dense_position(value, self.states.len()) {
            (self.states[byte] >> shift) & ALIAS_BOTH_BITS
        } else {
            self.overflow_slot(value)
                .map_or(0, |slot| self.overflow[slot].1)
        }
    }

    #[inline]
    pub(crate) fn can_alias(&self, value: ValueId) -> bool {
        (self.state(value) & ALIAS_CROSS_TYPE_BIT) != 0
    }

    #[inline]
    pub(crate) fn can_alias_same_type(&self, value: ValueId) -> bool {
        (self.state(value) & ALIAS_SAME_TYPE_BIT) != 0
    }
}

pub(crate) fn emit(
    operation: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
    function: usize,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let result = operation.result.as_ref().ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let constraints = builder.constraints;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (operand, source_type) = match operation.payload() {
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
    let normalization = super::conversion_policy::normalization(operation.payload(), scalar_type)
        .ok_or_else(invalid)?;
    // Both signed and unsigned bytes are already extended to word registers.
    // Comparing that word with zero tests the byte without changing its bits.
    if normalization == selected_instructions::SelectedInstructionKind::MaterializeBooleanNotEqual {
        return builder.emit_nonzero_boolean(
            input,
            *result,
            operation_provenance(operation, [*operand, result.value]),
        );
    }
    if normalization == selected_instructions::SelectedInstructionKind::CopyI64
        && builder.conversion_alias_plan.can_alias(result.value)
    {
        builder
            .pending_provenance
            .extend_operations([operation.operation]);
        builder
            .pending_provenance
            .extend_work(operation.work.iter().copied());
        return Ok(input);
    }
    let output = builder.register(result.value, result.definition_site, scalar_type)?;
    builder.emit(
        normalization,
        crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
            normalization,
            constraints,
        ),
        &[input, output],
        operation_provenance(operation, [*operand, result.value]),
    )?;
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::ConversionAliasPlan;
    use crate::instruction_selection::selection::value_transport;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn,
        LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerValue, MachineId,
        OperationId, ValueId,
    };
    use target::NativeTarget;

    #[test]
    fn byte_views_materialize_nonzero_truth() {
        use crate::instruction_selection::selection::structural::access_lifecycles::tests::{
            execute, targets, with_builder,
        };
        use selected_instructions::SelectedInstructionKind;

        let operand = ValueId::new(1).unwrap();
        let value = ValueId::new(2).unwrap();
        for target in targets() {
            for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
                let source_type =
                    ClosedScalarType::Integer(ClosedIntegerType::new(sign, 8).unwrap());
                with_builder(target, |builder, row| {
                    let site = ValueDefinitionSite::FunctionParameter(0);
                    let input = builder.register(operand, site, source_type).unwrap();
                    builder
                        .definitions
                        .push((operand, input, site, source_type));
                    builder.conversion_alias_plan.states = vec![u8::MAX];
                    assert!(builder.conversion_alias_plan.can_alias(value));
                    let operation = LegalizedScalarInstruction {
                        kind: Kind::ScalarRepresentationView {
                            operand,
                            source_type,
                        },
                        result: Some(LegalizedValueDefinition {
                            value,
                            definition_site: ValueDefinitionSite::Node {
                                block: BlockId::new(1).unwrap(),
                                node: 0,
                            },
                            scalar_type: ClosedScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                        }),
                        operation: row.operation,
                        effect: row.effect,
                        ownership: row.ownership.into(),
                        work: row.work.into(),
                    };
                    let output =
                        super::emit(&super::EmissionRow::fixture(&operation), builder, 0).unwrap();
                    assert_ne!(input, output);
                    let instructions = &builder.instructions;
                    assert_eq!(instructions.len(), 2);
                    assert_eq!(
                        instructions[0].kind,
                        SelectedInstructionKind::CompareI64Zero
                    );
                    assert_eq!(
                        instructions[1].kind,
                        SelectedInstructionKind::MaterializeBooleanNotEqual
                    );
                    let mut registers = vec![0; builder.registers.len() + 1];
                    for bits in u8::MIN..=u8::MAX {
                        let word = match sign {
                            IntegerSign::Unsigned => u64::from(bits),
                            IntegerSign::Signed => i64::from(bits as i8) as u64,
                        };
                        registers[input.0 as usize] = word;
                        registers[output.0 as usize] = u64::MAX;
                        execute(instructions, &mut registers, &mut []);
                        assert_eq!(registers[output.0 as usize], u64::from(bits != 0));
                        assert_eq!(registers[input.0 as usize], word);
                    }
                });
            }
        }
    }

    #[test]
    fn packed_alias_rejections_preserve_adjacent_permissions() {
        let mut plan = ConversionAliasPlan {
            states: vec![255, 195],
            ..Default::default()
        };
        let value = |raw| ValueId::new(raw).unwrap();
        plan.reject_cross_type(value(2));
        assert!(plan.reject_both(value(3)));
        assert!(plan.reject_both(value(4)));
        assert!(!plan.reject_both(value(4)));
        assert!(!plan.reject_both(value((1 << 32) + 1)));
        assert_eq!(plan.states, [7, 195]);
        assert!(plan.can_alias(value(1)));
        assert!(plan.can_alias_same_type(value(2)));
        assert!(!plan.can_alias(value(2)));
        assert!(plan.can_alias(value(5)));
        assert!(plan.can_alias(value(8)));
        assert!(!plan.can_alias(value(9)));
    }

    #[test]
    fn conversion_alias_plan_allows_pure_scalar_uses_and_rejects_return_boundary() {
        let u8_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let block_1 = BlockId::new(1).unwrap();
        let v_src = ValueId::new(1).unwrap();
        let v_aliased = ValueId::new(2).unwrap();
        let v_returned = ValueId::new(3).unwrap();
        let v_sum = ValueId::new(4).unwrap();
        let def = |value, node, ty| LegalizedValueDefinition {
            value,
            definition_site: ValueDefinitionSite::Node {
                block: block_1,
                node,
            },
            scalar_type: ClosedScalarType::Integer(ty),
        };
        let row = |operation, result, kind| LegalizedScalarInstruction {
            operation: OperationId::new(operation).unwrap(),
            effect: EffectLink {
                input: operation,
                output: operation + 1,
            },
            result,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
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
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: Vec::new(),
            entry_block: block_1,
            structural: None,
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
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
                    ownership: Vec::new().into(),
                    work: Vec::new().into(),
                }),
            }],
        };
        let required = value_transport::required_values(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[v_sum],
            Default::default(),
        );
        let plan = ConversionAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[],
            &required,
        );
        assert!(plan.can_alias(v_aliased));
        assert!(!plan.can_alias(v_returned));
    }

    #[test]
    fn conversion_alias_plan_allows_subslice_byte_sequence_length_for_reads() {
        use legalized_operations::{
            LegalizedScalarInstruction, LegalizedScalarInstructionKind as Kind,
            LegalizedScalarReturn, LegalizedScalarReturnValue, LegalizedScalarTerminator,
            LegalizedValueDefinition,
        };
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use semantic_vocabulary::{
            BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, MachineId,
            ObligationId, OperationId, PlaceId, ValueId,
        };
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let u8_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let block_1 = BlockId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let v_len = ValueId::new(1).unwrap();
        let v_idx = ValueId::new(2).unwrap();
        let v_byte = ValueId::new(3).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let function = crate::test_support::fixtures::FunctionFixture {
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
            entry_block: block_1,
            structural: None,
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: v_len,
                            definition_site: ValueDefinitionSite::Node {
                                block: block_1,
                                node: 0,
                            },
                            scalar_type: ClosedScalarType::Integer(u64_ty),
                        }),
                        kind: Kind::ByteSequenceLength {
                            source: StructuralArgument {
                                place,
                                path: Vec::new().into(),
                                access: StructuralAccess::SharedBorrow,
                            },
                            indices: Vec::new().into(),
                            length_byte_offset: 8,
                        },
                        work: Vec::new().into(),
                        effect,
                        ownership: Vec::new().into(),
                    },
                    LegalizedScalarInstruction {
                        operation: OperationId::new(2).unwrap(),
                        result: Some(LegalizedValueDefinition {
                            value: v_byte,
                            definition_site: ValueDefinitionSite::Node {
                                block: block_1,
                                node: 1,
                            },
                            scalar_type: ClosedScalarType::Integer(u8_ty),
                        }),
                        kind: Kind::ByteSequenceRead {
                            source: StructuralArgument {
                                place,
                                path: Vec::new().into(),
                                access: StructuralAccess::SharedBorrow,
                            },
                            indices: Vec::new().into(),
                            index: v_idx,
                            length: v_len,
                            obligation: ObligationId::new(1).unwrap(),
                            accepted_fact:
                                optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                    [1; 32],
                                ),
                        },
                        work: Vec::new().into(),
                        effect,
                        ownership: Vec::new().into(),
                    },
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    effect,
                    value: LegalizedScalarReturnValue::Unit,
                    ownership: Vec::new().into(),
                    work: Vec::new().into(),
                }),
            }],
        };
        let required = value_transport::required_values(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[],
            Default::default(),
        );
        let plan = ConversionAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[],
            &required,
        );
        assert!(plan.can_alias(v_len));
    }

    #[test]
    fn conversion_alias_plan_allows_same_type_fragment_read_into_store_and_rejects_return() {
        use operation_operands::values::AbstractResult;
        use semantic_vocabulary::{PlaceId, StructuralFieldId};
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let block_1 = BlockId::new(1).unwrap();
        let source_place = PlaceId::new(1).unwrap();
        let destination_place = PlaceId::new(2).unwrap();
        let v_stored = ValueId::new(1).unwrap();
        let v_returned = ValueId::new(2).unwrap();
        let v_len = ValueId::new(u64::MAX).unwrap();
        let v_pinned = ValueId::new(65_535).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let def = |value, node| LegalizedValueDefinition {
            value,
            definition_site: ValueDefinitionSite::Node {
                block: block_1,
                node,
            },
            scalar_type: ClosedScalarType::Integer(u64_ty),
        };
        let row = |operation, result, kind| LegalizedScalarInstruction {
            operation: OperationId::new(operation).unwrap(),
            effect,
            result,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
            kind,
        };
        let arg = |place| StructuralArgument {
            place,
            path: Vec::new().into(),
            access: StructuralAccess::SharedBorrow,
        };
        let function = crate::test_support::fixtures::FunctionFixture {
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
            entry_block: block_1,
            structural: None,
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_1,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: vec![
                    // Fragment read stored to a structural field: allowed only for same-type alias.
                    row(
                        1,
                        Some(def(v_stored, 0)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(source_place),
                            case: None,
                            field: StructuralFieldId::new(1).unwrap(),
                        },
                    ),
                    row(
                        2,
                        None,
                        Kind::PrimitiveLocalStore {
                            destination: destination_place,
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
                            source: arg(source_place),
                            indices: Vec::new().into(),
                            length_byte_offset: 8,
                        },
                    ),
                    row(
                        4,
                        None,
                        Kind::PrimitiveLocalStore {
                            destination: destination_place,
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
                            source: arg(source_place),
                            case: None,
                            field: StructuralFieldId::new(2).unwrap(),
                        },
                    ),
                    // Fragment read returned directly: must reject both alias modes.
                    row(
                        6,
                        Some(def(v_returned, 3)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(source_place),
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
                    ownership: Vec::new().into(),
                    work: Vec::new().into(),
                }),
            }],
        };
        let required = value_transport::required_values(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[v_pinned],
            Default::default(),
        );
        let plan = ConversionAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[v_pinned],
            &required,
        );
        assert_eq!(plan.states, [1]);
        assert_eq!(plan.overflow.len(), 2);
        assert!(plan.can_alias_same_type(v_stored));
        assert!(!plan.can_alias(v_stored));
        assert!(plan.can_alias_same_type(v_len));
        assert!(!plan.can_alias(v_len));
        assert!(!plan.can_alias_same_type(v_pinned));
        assert!(!plan.can_alias_same_type(v_returned));
    }

    #[test]
    fn conversion_alias_plan_rejects_field_read_into_exact_arithmetic_and_allows_non_exact_or_widen()
     {
        use legalized_operations::LegalizedExactIntegerOperator;
        use optimization_core::AcceptedObligationFactIdentity;
        use semantic_vocabulary::{ObligationId, PlaceId, StructuralFieldId};
        use terminal_psi::{StructuralAccess, StructuralArgument};

        let u64_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u32_ty = ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let block_id = BlockId::new(1).unwrap();
        let source_place = PlaceId::new(1).unwrap();
        let v_exact_field = ValueId::new(1).unwrap();
        let v_wrap_field = ValueId::new(2).unwrap();
        let v_param = ValueId::new(3).unwrap();
        let v_widened = ValueId::new(4).unwrap();
        let v_exact_sum = ValueId::new(5).unwrap();
        let v_wrap_sum = ValueId::new(6).unwrap();
        let v_final = ValueId::new(7).unwrap();
        let v_elem_len = ValueId::new(8).unwrap();
        let v_byte_len = ValueId::new(9).unwrap();
        let v_len_sum = ValueId::new(10).unwrap();

        let def = |value, scalar_type, node| LegalizedValueDefinition {
            value,
            scalar_type: ClosedScalarType::Integer(scalar_type),
            definition_site: ValueDefinitionSite::Node {
                block: block_id,
                node,
            },
        };
        let row = |operation, result, kind| LegalizedScalarInstruction {
            operation: OperationId::new(operation).unwrap(),
            result,
            kind,
            effect,
            ownership: Vec::new().into(),
            work: Vec::new().into(),
        };
        let arg = |place| StructuralArgument {
            place,
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![ValueShape::integer(8, 8)],
                result: Some(ValueShape::integer(8, 8)),
            },
        )
        .unwrap();
        let parameter_placement = call_plan.parameters[0].clone();
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            structural: None,
            entry_block: block_id,
            parameters: vec![legalized_operations::LegalizedScalarParameter {
                value: v_param,
                scalar_type: ClosedScalarType::Integer(u32_ty),
                definition_site: ValueDefinitionSite::FunctionParameter(0),
                placement: parameter_placement,
            }],
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_id,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: vec![
                    row(
                        2,
                        Some(def(v_exact_field, u64_ty, 2)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(source_place),
                            case: None,
                            field: StructuralFieldId::new(1).unwrap(),
                        },
                    ),
                    row(
                        3,
                        Some(def(v_wrap_field, u64_ty, 3)),
                        Kind::StructuralScalarFieldRead {
                            source: arg(source_place),
                            case: None,
                            field: StructuralFieldId::new(2).unwrap(),
                        },
                    ),
                    row(
                        4,
                        Some(def(v_widened, u64_ty, 4)),
                        Kind::IntegerWiden {
                            operand: v_param,
                            source_type: u32_ty,
                        },
                    ),
                    row(
                        5,
                        Some(def(v_exact_sum, u64_ty, 5)),
                        Kind::ExactBinary {
                            operator: LegalizedExactIntegerOperator::Add,
                            left: v_exact_field,
                            right: v_widened,
                            obligation: ObligationId::new(1).unwrap(),
                            accepted_fact: AcceptedObligationFactIdentity::from_bytes([1u8; 32]),
                        },
                    ),
                    row(
                        6,
                        Some(def(v_wrap_sum, u64_ty, 6)),
                        Kind::WrappingAdd {
                            left: v_wrap_field,
                            right: v_exact_sum,
                        },
                    ),
                    row(
                        7,
                        Some(def(v_elem_len, u64_ty, 7)),
                        Kind::ElementViewLength {
                            source: arg(source_place),
                            indices: Vec::new().into(),
                            length_byte_offset: 8,
                        },
                    ),
                    row(
                        8,
                        Some(def(v_byte_len, u64_ty, 8)),
                        Kind::ByteSequenceLength {
                            source: arg(source_place),
                            indices: Vec::new().into(),
                            length_byte_offset: 8,
                        },
                    ),
                    row(
                        9,
                        Some(def(v_len_sum, u64_ty, 9)),
                        Kind::ExactBinary {
                            operator: LegalizedExactIntegerOperator::Add,
                            left: v_elem_len,
                            right: v_byte_len,
                            obligation: ObligationId::new(2).unwrap(),
                            accepted_fact: AcceptedObligationFactIdentity::from_bytes([2u8; 32]),
                        },
                    ),
                    row(
                        10,
                        Some(def(v_final, u64_ty, 10)),
                        Kind::BitwiseXor {
                            left: v_wrap_sum,
                            right: v_len_sum,
                        },
                    ),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    effect,
                    value: LegalizedScalarReturnValue::Value {
                        value: v_final,
                        scalar_type: ClosedScalarType::Integer(u64_ty),
                    },
                    ownership: Vec::new().into(),
                    work: Vec::new().into(),
                }),
            }],
        };
        let required = value_transport::required_values(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[],
            Default::default(),
        );
        let plan = ConversionAliasPlan::analyze(
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::test_support::fixture_slab(function.clone()),
            ),
            &[],
            &required,
        );
        assert!(
            !plan.can_alias_same_type(v_exact_field) && !plan.can_alias(v_exact_field),
            "field read feeding ExactBinary must not alias away its ValueId"
        );
        assert!(
            !plan.can_alias_same_type(v_elem_len) && !plan.can_alias(v_elem_len),
            "ElementViewLength feeding ExactBinary must not alias away its ValueId"
        );
        assert!(
            !plan.can_alias_same_type(v_byte_len) && !plan.can_alias(v_byte_len),
            "ByteSequenceLength feeding ExactBinary must not alias away its ValueId"
        );
        assert!(
            plan.can_alias_same_type(v_wrap_field) && plan.can_alias(v_wrap_field),
            "field read feeding only non-exact arithmetic remains aliasable"
        );
        assert!(
            plan.can_alias(v_widened),
            "IntegerWiden feeding ExactBinary remains aliasable"
        );
    }
}
