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

// Each group expands to a pattern, so the declaration and encoding checks
// share only operation membership. Each check still compares its own inputs
// against the required memory, trap, operand and register effects.
macro_rules! semantic_group {
    ($name:ident: $( $variant:ident ),+ $(,)?) => {
        macro_rules! $name {
            () => { $( MachineSemanticKind::$variant )|+ };
        }
    };
}

// PackedShuffleGeneralI16x8 also writes register operand 3. Its positional
// roster is validated separately in encoded_packed_memory.
semantic_group! { packed_binary_without_register_write:
    PackedAddI16x8, PackedSubI16x8, PackedShuffleI16x8, PackedAddU8x16, PackedMinI16x8,
    PackedCmpGtI16x8, PackedBitAndI16x8, PackedBitAndNotI16x8, PackedAddU32x4,
    PackedUdotU8x16ToU32x4, PackedBitXorU64x2, PackedClmulStepU64x2, PackedAesEncryptRound,
    PackedAesEncryptLastRound, PackedAesDecryptRound, PackedAesDecryptLastRound,
    PackedSha256Message1, PackedSha256Message2, PackedAddF32x4, PackedSubF32x4, PackedMulF32x4,
    PackedAbsDiffI16x8, PackedMulI16x8, PackedTblU8x16, PackedAlignRightBytesU8x16,
    PackedBitOrU8x16, PackedCmpEqU8x16, PackedCmpGtI8x16, PackedBitAndU8x16, PackedBitAndU32x4,
    PackedBitAndNotU32x4, PackedBitXorU32x4, PackedBitOrU32x4, PackedSubU8x16, PackedMinU8x16,
    PackedMaxU8x16, PackedCmpEqU32x4, PackedCmpGtI32x4, PackedDivF32x4, PackedAddF64x2,
    PackedSubF64x2, PackedMulF64x2, PackedDivF64x2, PackedMinF32x4, PackedMaxF32x4,
    PackedMinF64x2, PackedMaxF64x2, PackedCmpEqF32x4, PackedCmpLtF32x4, PackedCmpLeF32x4,
    PackedCmpEqF64x2, PackedCmpLtF64x2, PackedCmpLeF64x2, PackedMulHighI16x8,
    PackedMulHighRoundScaleI16x8, PackedAddU64x2, PackedSubU64x2, PackedMaxI16x8,
    PackedCmpEqI16x8, PackedSaturatingAddU8x16, PackedSaturatingSubU8x16,
    PackedSaturatingAddI8x16, PackedSaturatingSubI8x16, PackedSaturatingAddI16x8,
    PackedSaturatingSubI16x8, PackedSaturatingAddU16x8, PackedSaturatingSubU16x8, PackedMinI8x16,
    PackedMaxI8x16, PackedMinU16x8, PackedMaxU16x8, PackedMinI32x4, PackedMaxI32x4,
    PackedMinU32x4, PackedMaxU32x4, PackedAvgU8x16, PackedAvgU16x8, PackedMulHighU16x8,
    PackedMulAddWordsToI32x4, PackedMulAddBytesU8I8SatToI16x8, PackedCmpEqU64x2, PackedCmpGtI64x2,
    PackedMulI32x4, PackedSubI32x4, PackedPackI32x4PairToI16x8Saturating, PackedConcatU8x8,
    PackedWidenAddU8x8ToI16x8, PackedWidenAddLowU8x16ToI16x8, PackedWidenAddHighU8x16ToI16x8,
    PackedNarrowPairI16x8ToU8x16Saturating,
}

semantic_group! { packed_ternary_without_dot_product:
    PackedFmaF32x4, PackedSha256Rounds2, PackedFmaF64x2, PackedBitSelectF32x4,
    PackedTableLookup2U8x16,
}

semantic_group! { packed_dot_product:
    PackedUdotAddU8x16ToU32x4, PackedSdotAddI8x16ToI32x4, PackedUsdotAddU8I8x16ToI32x4,
}

semantic_group! { packed_unary_16_to_16:
    PackedShiftRightArithmeticI16x8, PackedShiftRightArithmeticI32x4,
    PackedRoundingShiftRightArithmeticI32x4, PackedShiftLeftU32x4, PackedShiftRightLogicalU32x4,
    PackedShiftLeftI16x8, PackedShiftRightLogicalI16x8, PackedShiftLeftU64x2,
    PackedShiftRightLogicalU64x2, PackedShiftLeftBytesU8x16, PackedShiftRightBytesU8x16,
    PackedShuffleU32x4, PackedAbsI16x8, PackedAbsI8x16, PackedAbsI32x4, PackedSqrtF32x4,
    PackedNegF32x4, PackedSqrtF64x2, PackedConvertI32x4ToF32x4,
    PackedConvertF32x4ToI32x4Saturating, PackedDeinterleave3U8x16, PackedInterleave3U8x16,
    PackedDeinterleave4U8x16, PackedInterleave4U8x16, PackedInterleave4U8x8,
    PackedWidenLowI16x8ToI32x4, PackedWidenHighI16x8ToI32x4,
}

semantic_group! { packed_vector_load:
    PackedLoad128, PackedLoad512, PackedLoad256, PackedBroadcastLoad64To256,
    PackedBroadcastLoad128To256, PackedLoad64ZeroExtend, PackedLoad32ZeroExtend,
    PackedLoad32ZeroExtendIndexed, PackedLoad32ScaledIndexed, PackedLoad64ZeroExtendIndexed,
    PackedLoad128Indexed, PackedLoad256Indexed, PackedLoad128Pair,
    PackedDeinterleave3U8x16MemToRegs, PackedDeinterleave4U8x16MemToRegs,
}

semantic_group! { packed_vector_store:
    PackedStore128, PackedStore128Streaming, PackedStore512, PackedStore256, PackedStore64,
    PackedStore32, PackedStore32Indexed, PackedStore128Indexed, PackedStore256Indexed,
    PackedStore64Indexed, PackedStore128Pair, PackedInterleave3U8x16RegsToMem,
    PackedInterleave4U8x16RegsToMem, PackedInterleave4U8x8RegsToMem,
}

semantic_group! { pointer_load_forms:
    Load8, Load16, Load32, Load64, Load64Pair, Load8Indexed, Load16Indexed, Load32Indexed,
    Load64Indexed, LoadIndexed8, LoadIndexed16, LoadIndexed32, LoadIndexed64, CompareMemI64,
    CompareMemByteImmediate, CompareMemI64Immediate, AddMemI64, LoadPacked3, LoadPacked5,
    LoadPacked6, LoadPacked7,
}

semantic_group! { frame_store_forms:
    Store64, Store8Frame, Store16Frame, Store32Frame, PackedStore256Frame, PackedStore512Frame,
    PackedStore128Frame, PackedStore128FramePair, StoreFloat64Frame, SaveFloatingControl,
}

semantic_group! { frame_load_forms:
    Load8Frame, Load16Frame, Load32Frame, Load64Frame, PackedLoad256Frame, PackedLoad512Frame,
    PackedLoad128Frame, PackedLoad128FramePair, LoadFloat64Frame, RestoreFloatingControl,
}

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
