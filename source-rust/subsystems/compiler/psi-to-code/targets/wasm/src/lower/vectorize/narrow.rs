//! The stack backend sees the conversion before register-stage inlining.
//! Prove the low-halfword expression and both bit views from their admitted
//! bodies. A different mask, an escaping borrow or any extra operation keeps
//! the call in the scalar loop.

use abstract_operations::{AbstractOperation as Operation, AbstractOperationPlan};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId};
use terminal_psi::{StructuralAccess, StructuralPathSegment};

fn unary_body(
    plan: &AbstractOperationPlan,
    callee: MachineId,
    source: IntegerType,
    target: IntegerType,
) -> Option<(ValueId, &[Operation], ValueId)> {
    let function = plan.function(callee)?;
    let [parameter] = function.parameters.as_slice() else {
        return None;
    };
    let [block] = function.blocks.as_slice() else {
        return None;
    };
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
    let declared = function.result.scalar()?;
    (function.entry == block.block
        && parameter.scalar_type == ScalarType::Integer(source)
        && declared.scalar_type == ScalarType::Integer(target)
        && *scalar_type == declared.scalar_type
        && *result == declared.value
        && function.structural_parameters.is_empty()
        && function.entry_claims.is_empty()
        && function.block_entry_claims.is_empty()
        && function.published_service_ceiling.is_empty()
        && block.parameters.is_empty()
        && block.structural_parameters.is_empty()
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
    let Operation::Call {
        callee,
        arguments,
        result,
        scalar_type,
        suspension_crossing: None,
        requirement_obligations,
        crash_continuations,
        ..
    } = call
    else {
        return None;
    };
    if arguments.as_slice() != [argument]
        || *scalar_type != ScalarType::Integer(target)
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
        && *storage_scalar == *scalar_type
        && loaded.scalar_type == *scalar_type
        && *released == reference.place
        && release_path.is_empty()
        && returned == loaded.value)
        .then_some(*result)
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
    *operand == input
        && *source_type == word
        && *target_type == wide
        && bit_view(plan, reinterpret_word, *widened, wide, bits) == Some(*left)
        && *scalar_type == ScalarType::Integer(bits)
        && right == mask
        && *mask_type == bits
        && cast_input == masked
        && *from == bits
        && *to == low
        && bit_view(plan, reinterpret_halfword, *truncated, low, halfword) == Some(returned)
}
