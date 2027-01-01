// Support recognizer in `vectorize` that proves a unary callee performs an
// exact wrapping `i32 -> i16` low-halfword narrowing via two zero-offset bit views.

use abstract_operations::{
    AbstractCallTarget, AbstractOperation as Operation, AbstractOperationPlan,
    AbstractStructuralCallResult,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId};
use terminal_psi::{StructuralAccess, StructuralPathSegment};

fn unary_body(
    plan: &AbstractOperationPlan,
    callee: MachineId,
    source: IntegerType,
    target: IntegerType,
) -> Option<(ValueId, &[Operation], ValueId)> {
    let function = plan.function(callee)?;
    let [parameter] = function.parameters.as_ref() else {
        return None;
    };
    let [block] = function.blocks.as_slice() else {
        return None;
    };
    let declared = function.result.scalar()?;
    if function.entry != block.block
        || parameter.scalar_type != ScalarType::Integer(source)
        || declared.scalar_type != ScalarType::Integer(target)
        || !function.structural_parameters.is_empty()
        || !function.entry_claims.is_empty()
        || !function.block_entry_claims.is_empty()
        || !function.published_service_ceiling.is_empty()
        || !block.parameters.is_empty()
        || !block.structural_parameters.is_empty()
    {
        return None;
    }
    let (
        Operation::Return {
            result,
            value,
            scalar_type,
            cleanup_actions,
            ..
        },
        body,
    ) = block.operations.split_last()?
    else {
        return None;
    };
    (*scalar_type == declared.scalar_type
        && *result == declared.value
        && cleanup_actions.is_empty())
    .then_some((parameter.value, body, *value))
}

// A shared, zero-offset read of a fresh private slot changes only signedness.
fn bit_view(
    plan: &AbstractOperationPlan,
    call: &Operation,
    argument: ValueId,
    source: IntegerType,
    target: IntegerType,
) -> Option<ValueId> {
    let Operation::CallStructural {
        callee: AbstractCallTarget::Machine(callee),
        opening: None,
        arguments,
        structural_arguments,
        claim_transfers,
        result: AbstractStructuralCallResult::Scalar(result),
        suspension_crossing: None,
        requirement_obligations,
        crash_continuations,
        ..
    } = call
    else {
        return None;
    };
    if arguments.as_slice() != [argument]
        || !structural_arguments.is_empty()
        || !claim_transfers.is_empty()
        || result.scalar_type != ScalarType::Integer(target)
        || !requirement_obligations.is_empty()
        || !crash_continuations.is_empty()
    {
        return None;
    }
    let (parameter, body, returned) = unary_body(plan, *callee, source, target)?;
    let [
        Operation::EstablishPrimitiveLocal {
            result: slot,
            value,
            range_obligation: None,
            ..
        },
        Operation::IntegerConstant {
            result: offset,
            observed: None,
            value: IntegerValue::Unsigned(0),
            ..
        },
        Operation::EstablishReference {
            result: reference,
            source: borrowed,
            storage: Some(storage),
            ..
        },
        Operation::PrimitiveScalarRead {
            source: read,
            path,
            result: loaded,
            storage_scalar,
            ..
        },
        Operation::ReleaseReference {
            source: released,
            path: release_path,
            ..
        },
    ] = body
    else {
        return None;
    };
    (value.value == parameter
        && value.scalar_type == ScalarType::Integer(source)
        && slot.is_unrestricted_plain()
        && reference.is_affine_plain()
        && borrowed.place == slot.place
        && borrowed.access == StructuralAccess::SharedBorrow
        && borrowed.path.is_empty()
        && storage.byte_offset == *offset
        && storage.window_end.is_none()
        && storage.stored_scalar == Some(value.scalar_type)
        && *read == reference.place
        && path.as_slice() == [StructuralPathSegment::Referent]
        && *storage_scalar == result.scalar_type
        && loaded.scalar_type == result.scalar_type
        && *released == reference.place
        && release_path.is_empty()
        && returned == loaded.value)
        .then_some(result.value)
}

pub(super) fn wraps_word_to_halfword(plan: &AbstractOperationPlan, callee: MachineId) -> bool {
    use IntegerSign::{Signed, Unsigned};
    let [Ok(word), Ok(wide), Ok(bits), Ok(low), Ok(halfword)] = [
        (Signed, 32),
        (Signed, 64),
        (Unsigned, 64),
        (Unsigned, 16),
        (Signed, 16),
    ]
    .map(|(sign, width)| IntegerType::new(sign, width)) else {
        return false;
    };
    let Some((input, body, returned)) = unary_body(plan, callee, word, halfword) else {
        return false;
    };
    let [
        Operation::IntegerWiden {
            operand,
            result: widened,
            source_type,
            target_type,
            ..
        },
        reinterpret_word,
        Operation::IntegerConstant {
            result: mask,
            observed: None,
            scalar_type,
            value: IntegerValue::Unsigned(0xffff),
            ..
        },
        Operation::IntegerBitwiseAnd {
            left,
            right,
            result: masked,
            scalar_type: mask_type,
            ..
        },
        Operation::IntegerExactCast {
            operand: cast_input,
            result: truncated,
            source_type: from,
            target_type: to,
            ..
        },
        reinterpret_halfword,
    ] = body
    else {
        return false;
    };
    // Verify all local scalar/type invariants before resolving the two callee
    // `bit_view` bodies in `plan`.
    *operand == input
        && *source_type == word
        && *target_type == wide
        && *scalar_type == ScalarType::Integer(bits)
        && right == mask
        && *mask_type == bits
        && cast_input == masked
        && *from == bits
        && *to == low
        && bit_view(plan, reinterpret_word, *widened, wide, bits) == Some(*left)
        && bit_view(plan, reinterpret_halfword, *truncated, low, halfword) == Some(returned)
}

#[cfg(test)]
mod tests {
    use super::*;
    use abstract_operations::{
        AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractParameter, AbstractResult,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, ObligationId, OperationId, PlaceId, StructuralTypeId,
    };
    use terminal_psi::{
        ReferenceStorageView, SemanticFingerprint, StructuralArgument, StructuralMultiplicity,
        StructuralOperationResult, TerminalPsiIdentity, VocabularyMarker,
    };

    fn plain_result(place: u64, multiplicity: StructuralMultiplicity) -> StructuralOperationResult {
        StructuralOperationResult {
            place: PlaceId::new(place).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }
    }

    fn make_bit_view_fn(
        callee: u64,
        source: IntegerType,
        target: IntegerType,
        access: StructuralAccess,
        offset_value: u128,
        window_end: Option<(ValueId, ObligationId)>,
    ) -> AbstractFunction {
        let parameter_value = ValueId::new(1).unwrap();
        let offset_val = ValueId::new(2).unwrap();
        let loaded_val = ValueId::new(3).unwrap();
        let ret_val = ValueId::new(4).unwrap();
        let slot = plain_result(1, StructuralMultiplicity::Unrestricted);
        let reference = plain_result(2, StructuralMultiplicity::Affine);
        let op_id = OperationId::new(1).unwrap();
        let entry = BlockId::new(1).unwrap();
        AbstractFunction {
            machine: MachineId::new(callee).unwrap(),
            attachment: None,
            entry,
            parameters: std::sync::Arc::from([AbstractParameter {
                value: parameter_value,
                scalar_type: ScalarType::Integer(source),
            }]),
            structural_parameters: std::sync::Arc::from([]),
            result: AbstractFunctionResult::Scalar(AbstractResult {
                value: ret_val,
                scalar_type: ScalarType::Integer(target),
            }),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            blocks: vec![AbstractBlock {
                block: entry,
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::EstablishPrimitiveLocal {
                        psi_operation: op_id,
                        result: slot.clone(),
                        value: AbstractResult {
                            value: parameter_value,
                            scalar_type: ScalarType::Integer(source),
                        },
                        range_obligation: None,
                    },
                    Operation::IntegerConstant {
                        psi_operation: op_id,
                        observed: None,
                        result: offset_val,
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                        value: IntegerValue::Unsigned(offset_value),
                    },
                    Operation::EstablishReference {
                        psi_operation: op_id,
                        result: reference.clone(),
                        source: StructuralArgument {
                            place: slot.place,
                            access,
                            path: Vec::new().into(),
                        },
                        storage: Some(ReferenceStorageView {
                            byte_offset: offset_val,
                            window_end,
                            stored_scalar: Some(ScalarType::Integer(source)),
                        }),
                    },
                    Operation::PrimitiveScalarRead {
                        storage_scalar: ScalarType::Integer(target),
                        psi_operation: op_id,
                        result: AbstractResult {
                            value: loaded_val,
                            scalar_type: ScalarType::Integer(target),
                        },
                        source: reference.place,
                        path: vec![StructuralPathSegment::Referent],
                    },
                    Operation::ReleaseReference {
                        psi_operation: op_id,
                        source: reference.place,
                        path: Vec::new(),
                    },
                    Operation::Return {
                        psi_edge: EdgeId::new(1).unwrap(),
                        result: ret_val,
                        value: loaded_val,
                        scalar_type: ScalarType::Integer(target),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        }
    }

    fn make_narrow_plan(
        mask_value: u128,
        view_access: StructuralAccess,
        offset_value: u128,
        window_end: Option<(ValueId, ObligationId)>,
    ) -> (AbstractOperationPlan, MachineId) {
        let word = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let wide = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let bits = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let low = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
        let halfword = IntegerType::new(IntegerSign::Signed, 16).unwrap();

        let main_id = MachineId::new(1).unwrap();
        let view_word_id = MachineId::new(2).unwrap();
        let view_half_id = MachineId::new(3).unwrap();
        let op_id = OperationId::new(1).unwrap();
        let entry = BlockId::new(1).unwrap();

        let v_in = ValueId::new(1).unwrap();
        let v_wide = ValueId::new(2).unwrap();
        let v_bits = ValueId::new(3).unwrap();
        let v_mask = ValueId::new(4).unwrap();
        let v_masked = ValueId::new(5).unwrap();
        let v_low = ValueId::new(6).unwrap();
        let v_half = ValueId::new(7).unwrap();
        let v_ret = ValueId::new(8).unwrap();

        let main_fn = AbstractFunction {
            machine: main_id,
            attachment: None,
            entry,
            parameters: std::sync::Arc::from([AbstractParameter {
                value: v_in,
                scalar_type: ScalarType::Integer(word),
            }]),
            structural_parameters: std::sync::Arc::from([]),
            result: AbstractFunctionResult::Scalar(AbstractResult {
                value: v_ret,
                scalar_type: ScalarType::Integer(halfword),
            }),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            blocks: vec![AbstractBlock {
                block: entry,
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::IntegerWiden {
                        psi_operation: op_id,
                        result: v_wide,
                        source_type: word,
                        target_type: wide,
                        operand: v_in,
                    },
                    Operation::CallStructural {
                        psi_operation: op_id,
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(view_word_id),
                        opening: None,
                        arguments: vec![v_wide],
                        structural_arguments: Vec::new(),
                        claim_transfers: Vec::new(),
                        result: AbstractStructuralCallResult::Scalar(AbstractResult {
                            value: v_bits,
                            scalar_type: ScalarType::Integer(bits),
                        }),
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                    },
                    Operation::IntegerConstant {
                        psi_operation: op_id,
                        observed: None,
                        result: v_mask,
                        scalar_type: ScalarType::Integer(bits),
                        value: IntegerValue::Unsigned(mask_value),
                    },
                    Operation::IntegerBitwiseAnd {
                        psi_operation: op_id,
                        result: v_masked,
                        scalar_type: bits,
                        left: v_bits,
                        right: v_mask,
                    },
                    Operation::IntegerExactCast {
                        psi_operation: op_id,
                        obligation: ObligationId::new(1).unwrap(),
                        result: v_low,
                        source_type: bits,
                        target_type: low,
                        operand: v_masked,
                    },
                    Operation::CallStructural {
                        psi_operation: op_id,
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(view_half_id),
                        opening: None,
                        arguments: vec![v_low],
                        structural_arguments: Vec::new(),
                        claim_transfers: Vec::new(),
                        result: AbstractStructuralCallResult::Scalar(AbstractResult {
                            value: v_half,
                            scalar_type: ScalarType::Integer(halfword),
                        }),
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                    },
                    Operation::Return {
                        psi_edge: EdgeId::new(1).unwrap(),
                        result: v_ret,
                        value: v_half,
                        scalar_type: ScalarType::Integer(halfword),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        };

        let plan = AbstractOperationPlan {
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([0u8; 32]),
            },
            entry: main_id,
            structural_types: Vec::new().into(),
            boundary_machines: Vec::new(),
            provider_candidates: Vec::new(),
            callables: Default::default(),
            identities: Default::default(),
            proved_value_ranges: Default::default(),
            functions: vec![
                main_fn,
                make_bit_view_fn(2, wide, bits, view_access, offset_value, window_end),
                make_bit_view_fn(3, low, halfword, StructuralAccess::SharedBorrow, 0, None),
            ],
        };
        (plan, main_id)
    }

    #[test]
    fn recognizes_wraps_word_to_halfword_and_rejects_mismatched_mask_or_borrow() {
        let (ok_plan, main_id) = make_narrow_plan(0xffff, StructuralAccess::SharedBorrow, 0, None);
        assert!(wraps_word_to_halfword(&ok_plan, main_id));

        let (bad_mask, _) = make_narrow_plan(0x00ff, StructuralAccess::SharedBorrow, 0, None);
        assert!(!wraps_word_to_halfword(&bad_mask, main_id));

        let (bad_access, _) = make_narrow_plan(0xffff, StructuralAccess::MutableBorrow, 0, None);
        assert!(!wraps_word_to_halfword(&bad_access, main_id));

        let (bad_offset, _) = make_narrow_plan(0xffff, StructuralAccess::SharedBorrow, 1, None);
        assert!(!wraps_word_to_halfword(&bad_offset, main_id));

        let (bad_window, _) = make_narrow_plan(
            0xffff,
            StructuralAccess::SharedBorrow,
            0,
            Some((ValueId::new(9).unwrap(), ObligationId::new(2).unwrap())),
        );
        assert!(!wraps_word_to_halfword(&bad_window, main_id));
    }
}
