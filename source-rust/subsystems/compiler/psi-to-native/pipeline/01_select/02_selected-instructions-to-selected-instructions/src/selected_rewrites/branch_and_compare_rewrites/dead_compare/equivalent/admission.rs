use optimization_core::OptimizationWorkBudget;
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
use crate::selected_rewrites::rewrites::condition_state::{immediate_bits, materialized_bits};

#[derive(Clone, Copy, PartialEq, Eq)]
enum CompareRight {
    Register(VirtualRegisterId),
    Literal(u64),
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
            CompareRight::Literal(immediate_bits(immediate)?),
        ),
        SelectedInstructionKind::CompareI64Zero => (operands[0], CompareRight::Literal(0)),
        _ => return None,
    };
    Some((operands, sides))
}

fn compare_sides(instruction: &SelectedInstruction) -> Option<(VirtualRegisterId, CompareRight)> {
    compare_sides_with_operands(instruction).map(|(_, sides)| sides)
}

fn right_bits(function: &SelectedFunction, side: CompareRight) -> Option<u64> {
    match side {
        CompareRight::Register(register) => materialized_bits(function, register).ok(),
        CompareRight::Literal(bits) => Some(bits),
    }
}

fn sides_equal(
    function: &SelectedFunction,
    victim: (VirtualRegisterId, CompareRight),
    shadow: (VirtualRegisterId, CompareRight),
    audited: &mut Vec<VirtualRegisterId>,
) -> bool {
    let left_equal = if victim.0 == shadow.0 {
        audited.push(victim.0);
        true
    } else if let Ok(victim_bits) = materialized_bits(function, victim.0) {
        materialized_bits(function, shadow.0).is_ok_and(|shadow_bits| victim_bits == shadow_bits)
    } else {
        false
    };
    if !left_equal {
        return false;
    }
    match (victim.1, shadow.1) {
        (CompareRight::Register(victim_register), CompareRight::Register(shadow_register))
            if victim_register == shadow_register =>
        {
            audited.push(victim_register);
            true
        }
        (victim_right, shadow_right) => {
            right_bits(function, victim_right).is_some_and(|victim_bits| {
                right_bits(function, shadow_right)
                    .is_some_and(|shadow_bits| victim_bits == shadow_bits)
            })
        }
    }
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, EquivalentCompareError> {
    admit_shadowed_compare(
        source,
        function_index,
        compare,
        environment,
        budget,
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
        |function, _victim_instruction, victim, event, audited| {
            let Some(site_sides) = compare_sides(event) else {
                return false;
            };
            sides_equal(function, victim.read, site_sides, audited)
        },
        |cone| {
            cone.per_unit_base
                .checked_add(
                    cone.elements
                        .checked_mul(cone.function_scan)
                        .and_then(|product| product.checked_mul(4))
                        .ok_or(EquivalentCompareError::IdentityOverflow)?,
                )
                .ok_or(EquivalentCompareError::IdentityOverflow)
        },
    )
}
