// Support module for `dead_compare::equivalent`: specializes
// `admit_shadowed_compare` to match reaching compares whose operands agree by
// register identity or materialized 64-bit constant value.
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    VirtualRegisterId,
};

use super::super::admission::{
    Admission, ShadowRefusals, ShadowVictim, admit_shadowed_compare, canonical_compare_operands,
};
use super::EquivalentCompareError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::condition_state::{
    ConditionStateError, ConditionWork, immediate_bits, materialized_bits,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum CompareRight {
    Register(VirtualRegisterId), // Right-hand operand of `CompareI64`.
    Literal(u64), // Immediate bits of `CompareI64Immediate` or `0` for `CompareI64Zero`.
}

fn compare_sides_with_operands(
    instruction: &SelectedInstruction,
) -> Option<(Vec<VirtualRegisterId>, (VirtualRegisterId, CompareRight))> {
    let operands = canonical_compare_operands(instruction)?;
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar-compare recognizer; non-compare kinds return None.
    let sides = match instruction.kind {
        SelectedInstructionKind::CompareI64 => (operands[0], CompareRight::Register(operands[1])),
        SelectedInstructionKind::CompareI64Immediate { immediate } => (
            operands[0],
            CompareRight::Literal(immediate_bits(immediate.into_integer_value())?),
        ),
        SelectedInstructionKind::CompareI64Zero => (operands[0], CompareRight::Literal(0)),
        _ => return None,
    };
    Some((operands, sides))
}

fn compare_sides(instruction: &SelectedInstruction) -> Option<(VirtualRegisterId, CompareRight)> {
    compare_sides_with_operands(instruction).map(|(_, sides)| sides)
}

fn right_bits(
    function: &SelectedFunction,
    side: CompareRight,
    work: &mut ConditionWork,
) -> Result<Option<u64>, ConditionStateError> {
    match side {
        CompareRight::Register(register) => match materialized_bits(function, register, work) {
            Ok(bits) => Ok(Some(bits)),
            Err(error @ (ConditionStateError::Overflow | ConditionStateError::Budget)) => {
                Err(error)
            }
            Err(
                ConditionStateError::Use
                | ConditionStateError::Producer
                | ConditionStateError::Literal,
            ) => Ok(None),
        },
        CompareRight::Literal(bits) => Ok(Some(bits)),
    }
}

fn sides_equal(
    function: &SelectedFunction,
    victim: (VirtualRegisterId, CompareRight),
    shadow: (VirtualRegisterId, CompareRight),
    audited: &mut Vec<VirtualRegisterId>,
    work: &mut ConditionWork,
) -> Result<bool, ConditionStateError> {
    let left_equal = if victim.0 == shadow.0 {
        audited.push(victim.0);
        true
    } else {
        match materialized_bits(function, victim.0, work) {
            Ok(victim_bits) => match materialized_bits(function, shadow.0, work) {
                Ok(shadow_bits) => victim_bits == shadow_bits,
                Err(error @ (ConditionStateError::Overflow | ConditionStateError::Budget)) => {
                    return Err(error);
                }
                Err(
                    ConditionStateError::Use
                    | ConditionStateError::Producer
                    | ConditionStateError::Literal,
                ) => false,
            },
            Err(error @ (ConditionStateError::Overflow | ConditionStateError::Budget)) => {
                return Err(error);
            }
            Err(
                ConditionStateError::Use
                | ConditionStateError::Producer
                | ConditionStateError::Literal,
            ) => false,
        }
    };
    if !left_equal {
        return Ok(false);
    }
    match (victim.1, shadow.1) {
        (CompareRight::Register(victim_register), CompareRight::Register(shadow_register))
            if victim_register == shadow_register =>
        {
            audited.push(victim_register);
            Ok(true)
        }
        (victim_right, shadow_right) => {
            let Some(victim_bits) = right_bits(function, victim_right, work)? else {
                return Ok(false);
            };
            let Some(shadow_bits) = right_bits(function, shadow_right, work)? else {
                return Ok(false);
            };
            Ok(victim_bits == shadow_bits)
        }
    }
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    work: &mut ConditionWork,
) -> Result<Admission<'source>, EquivalentCompareError> {
    admit_shadowed_compare(
        source,
        function_index,
        compare,
        environment,
        work,
        ShadowRefusals {
            source: EquivalentCompareError::SourceMismatch,
            unsupported_instruction: EquivalentCompareError::UnsupportedInstruction,
            constraint: EquivalentCompareError::ConstraintMismatch,
            unsupported_use: EquivalentCompareError::UnsupportedUse,
            overflow: EquivalentCompareError::IdentityOverflow,
            budget: EquivalentCompareError::WorkBudgetExceeded,
        },
        |instruction| {
            let (registers, sides) = compare_sides_with_operands(instruction)?;
            Some(ShadowVictim {
                registers,
                read: sides,
            })
        },
        |function, _victim_instruction, victim, event, audited, work| {
            let Some(site_sides) = compare_sides(event) else {
                return Ok(false);
            };
            sides_equal(function, victim.read, site_sides, audited, work)
        },
    )
}
