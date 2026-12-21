// Per-declaration admission validation (`validate_declaration`) for a
// `MachineEffectCatalog` entry against its target register constraint and ISA
// encoding rules.
//
// We check each declaration in four stages: `declaration` verifies the row's
// barrier, memory, trap, call, cleanup, and size-knowledge header;
// `applicability` verifies operand-aliasing and post-allocation optimization
// predicates; `encoded_effects` verifies canonical operand/implicit-unit
// rosters and control-flow shapes; and `encoded_memory` /
// `encoded_packed_memory` verify that every encoded memory/stack/trap triple
// matches the semantic kind's allowed footprint.

// Cross-declaration invariants — target architecture match, register-constraint
// root match, duplicate selected keys, declaration roster completeness, and
// canonical ISA catalog equality — live in `catalog.rs`
// (`validate_machine_effect_catalog` and `validate_isa_machine_effect_catalog`).

#[cfg(test)]
use register_model::RegisterOperandAccess;
use register_model::{RegisterInstructionConstraint, RegisterOperandConstraint};

#[cfg(test)]
mod atomic_tests;
#[cfg(test)]
mod float_result_policy_tests;
#[cfg(test)]
mod tests;

use super::{
    MachineAlternativeApplicability, MachineBarrier, MachineEffectCatalogValidationError,
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, MachineSizeKnowledge,
};

mod applicability;
mod declaration;
mod encoded_effects;
mod encoded_memory;
mod encoded_packed_memory;

use applicability::validate_applicability;
use declaration::{validate_declaration_header, validate_size_knowledge};
use encoded_effects::validate_encoded_effects;

fn has_policy_trap(semantic: MachineSemanticKind) -> bool {
    matches!(semantic, MachineSemanticKind::TrappingInteger(_))
        || matches!(semantic, MachineSemanticKind::FloatResultPolicy(form) if form.can_trap())
        || matches!(
            semantic,
            MachineSemanticKind::NearestIeeeFloatArithmetic(crate::IeeeFloatArithmeticForm {
                operation: crate::IeeeFloatArithmeticOperation::TruncateToInteger {
                    domain: crate::IeeeFloatToIntegerDomain::Trapping,
                    ..
                },
                ..
            })
        )
}

fn touches_external_state(semantic: MachineSemanticKind) -> bool {
    matches!(
        semantic,
        MachineSemanticKind::SaveFloatingControl
            | MachineSemanticKind::RestoreFloatingControl
            | MachineSemanticKind::PortWrite
            | MachineSemanticKind::SystemRegisterRead
            | MachineSemanticKind::SystemRegisterWrite
            | MachineSemanticKind::GlobalDescriptorTableLoad
            | MachineSemanticKind::GlobalDescriptorTableStore
            | MachineSemanticKind::FxStateSave
            | MachineSemanticKind::FxStateRestore
            | MachineSemanticKind::PrivilegeInterruptReturn
            | MachineSemanticKind::PrivilegeInterruptReturnFullContext
            | MachineSemanticKind::PrivilegeSystemReturn
            | MachineSemanticKind::PrivilegeSystemReturnFullContext
            | MachineSemanticKind::TaskRegisterActivate
            | MachineSemanticKind::InstalledInterruptCpuCheck
            | MachineSemanticKind::InstalledInterruptTaskCommit
            | MachineSemanticKind::InstalledInterruptTablePublication
            | MachineSemanticKind::TaskRegisterRead
            | MachineSemanticKind::CodeSegmentReload
            | MachineSemanticKind::DataSegmentReload
            | MachineSemanticKind::SegmentSelectorRead
            | MachineSemanticKind::ControlRegisterRead
            | MachineSemanticKind::ControlRegisterWrite
            | MachineSemanticKind::PortRegisterRead
            | MachineSemanticKind::PortRegisterWrite
            | MachineSemanticKind::ModelSpecificRead
            | MachineSemanticKind::ModelSpecificWrite
            | MachineSemanticKind::CpuPause
            | MachineSemanticKind::PrefetchRead
            | MachineSemanticKind::ProcessorHalt
            | MachineSemanticKind::SwapGsBase
            | MachineSemanticKind::CpuFeatureProbe
            | MachineSemanticKind::TimeStampCounterRead
            | MachineSemanticKind::SoftwareInterrupt
            | MachineSemanticKind::InterruptControl
            | MachineSemanticKind::MemoryFence
            | MachineSemanticKind::AtomicFence
            | MachineSemanticKind::AtomicAccess(_)
            | MachineSemanticKind::AccessorScalarAccess(_)
    )
}

fn positional_roster(
    constraint: &RegisterInstructionConstraint,
    inputs: usize,
    total: usize,
) -> bool {
    constraint.operands.len() == total
        && constraint
            .operands
            .iter()
            .enumerate()
            .all(|(position, operand)| {
                operand.operand as usize == position
                    && operand.access
                        == if position < inputs {
                            register_model::RegisterOperandAccess::Use
                        } else {
                            register_model::RegisterOperandAccess::Def
                        }
                    && operand.early_clobber == (position >= inputs)
                    && operand.fixed_view.is_none()
                    && operand.tied_to.is_none()
            })
}

fn encoded_scalar_constraint(constraint: &RegisterInstructionConstraint, inputs: usize) -> bool {
    constraint.implicit_uses.is_empty()
        && constraint.implicit_defs.is_empty()
        && !constraint.clobbers.is_empty()
        && positional_roster(constraint, inputs, 6)
}

fn implicit_roster_matches(
    encoded: &MachineEncodedEffects,
    constraint: &RegisterInstructionConstraint,
) -> bool {
    encoded.implicit_unit_uses == constraint.implicit_uses
        && encoded.implicit_unit_defs == constraint.implicit_defs
        && encoded.implicit_unit_clobbers == constraint.clobbers
}

fn call_roster_matches(
    encoded: &MachineEncodedEffects,
    constraint: &RegisterInstructionConstraint,
    arguments: &[RegisterOperandConstraint],
    results: &[RegisterOperandConstraint],
) -> bool {
    encoded
        .external_operand_reads
        .iter()
        .copied()
        .eq(arguments.iter().map(|operand| operand.operand))
        && encoded
            .external_operand_writes
            .iter()
            .copied()
            .eq(results.iter().map(|operand| operand.operand))
        && implicit_roster_matches(encoded, constraint)
}

pub(super) fn validate_declaration(
    architecture: target::Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
) -> Result<(), MachineEffectCatalogValidationError> {
    let semantic = declaration.semantic;
    validate_declaration_header(architecture, constraint, declaration)?;
    if declaration.alternatives.is_empty() {
        return Err(MachineEffectCatalogValidationError::EmptyAlternatives(
            semantic,
        ));
    }
    if declaration
        .alternatives
        .windows(2)
        .any(|pair| pair[0].key >= pair[1].key)
    {
        return Err(MachineEffectCatalogValidationError::NonCanonicalAlternatives(semantic));
    }
    let expected_family = semantic.into();
    for alternative in declaration.alternatives.iter() {
        if alternative.key.family != expected_family {
            return Err(MachineEffectCatalogValidationError::AlternativeFamilyMismatch(semantic));
        }
        if alternative.encoded.implicit_state != expected_family.implicit_state(architecture) {
            return Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
                semantic,
            ));
        }
        validate_applicability(constraint, alternative.applicability).map_err(|()| {
            MachineEffectCatalogValidationError::InvalidAlternativeApplicability(semantic)
        })?;
        validate_encoded_effects(
            architecture,
            constraint,
            declaration,
            alternative.applicability,
            &alternative.encoded,
        )
        .map_err(|()| MachineEffectCatalogValidationError::InvalidEncodedEffects(semantic))?;
        validate_size_knowledge(semantic, alternative.size)?;
    }
    Ok(())
}
