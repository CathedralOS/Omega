// We define the declarative `SelectedInstructionPairRule` grammar used by
// `SelectedLowering` literal folding. Each rule specifies:
// - `producer`, `consumer`, and `rewritten` `MachineSemanticKind`s.
// - `operand_shape` (`PairOperandShape`): whether the literal sits on the
//   right, left, or sole operand, how the rewritten result is formed, and what
//   trailing auxiliary-use or scratch-def operands may be dropped.
// - `immediate_bound` (`PairImmediateBound`): encoding range or exact literal
//   value required for admission.
// - `unit_effects` (`PairUnitEffects`) and `machine_effects`
//   (`PairMachineEffects`): fixed-view/early-clobber admission, fault discharge
//   (by literal value or consumer obligation), dead or operand-swapped implicit
//   unit defs, and the rule that baseline rewritten alternatives must stay
//   clobber-free while `OptimizationSelected` alternatives may carry clobbers.
//
// Supporting CFG/unit/alternative predicates live in `predicates.rs` and the
// concrete rule table lives in `rules.rs`.

use crate::selected_rewrites::successors::terminator_successors;
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
    RegisterOperandConstraint, RegisterUnitId, TargetRegisterEnvironmentConstraintKeys,
};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, MachineMemoryEffect, MachineSemanticKind, SaturatingCarrier,
    SelectedFunction, SelectedInstruction, SelectedInstructionKind, SelectedOperand,
    VirtualRegisterId,
};
use semantic_vocabulary::{IntegerSign, IntegerValue, ScalarType};

use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;
use crate::selected_rewrites::rewrites::block_edges::block_instructions;
use crate::selected_rewrites::rewrites::operand_probes::isolated_declaration;

pub(crate) mod predicates;
pub(crate) mod rules;

use predicates::{
    auxiliary_uses, dead_scratch, droppable_tail, fault_discharged_alternative,
    implicit_defs_covered, implicit_unit_used, indexed_pointer_read_matches, isolated_alternative,
    swapped_unit_readers_equality_only,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairResultDisposition {
    ScalarRegister,
    ImplicitUnits,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PairUnitEffects {
    pub consumer_fixed_view: PairConsumerBindingAdmission,
    pub consumer_early_clobber: PairConsumerBindingAdmission,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairConsumerBindingAdmission {
    Rejected,
    DroppedWithOperandList,
}

impl PairUnitEffects {
    pub(crate) const ISOLATED: Self = Self {
        consumer_fixed_view: PairConsumerBindingAdmission::Rejected,
        consumer_early_clobber: PairConsumerBindingAdmission::Rejected,
    };

    pub(crate) const BOUND_CONSUMER_OPERANDS: Self = Self {
        consumer_fixed_view: PairConsumerBindingAdmission::DroppedWithOperandList,
        ..Self::ISOLATED
    };

    pub(crate) const BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS: Self = Self {
        consumer_early_clobber: PairConsumerBindingAdmission::DroppedWithOperandList,
        ..Self::BOUND_CONSUMER_OPERANDS
    };

    pub(crate) fn admits_row_units(self, row: &RegisterInstructionConstraint) -> bool {
        row.implicit_uses.is_empty() && row.clobbers.is_empty()
    }

    pub(crate) fn admits_operand(self, operand: &RegisterOperandConstraint) -> bool {
        operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
    }

    pub(crate) fn admits_consumer(self, consumer: &SelectedInstruction) -> bool {
        let admits_fixed_view = matches!(
            self.consumer_fixed_view,
            PairConsumerBindingAdmission::DroppedWithOperandList
        );
        let admits_early_clobber = matches!(
            self.consumer_early_clobber,
            PairConsumerBindingAdmission::DroppedWithOperandList
        );
        consumer.operands.iter().all(|operand| {
            operand.tied_to.is_none()
                && (admits_fixed_view || operand.fixed_view.is_none())
                && (admits_early_clobber || !operand.early_clobber)
        })
    }

    pub(crate) fn admits_producer(self, producer: &SelectedInstruction) -> bool {
        producer.implicit_uses.is_empty()
            && producer.implicit_defs.is_empty()
            && producer.clobbers.is_empty()
            && producer.operands.iter().all(|operand| {
                operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
            })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PairMachineEffects {
    pub non_unit: PairNonUnitSurface,
    pub fault: PairFaultDischarge,
    pub unit_defs: PairUnitDefRelation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairNonUnitSurface {
    Isolated,
    IndexedPointerRead { index_operand: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairFaultDischarge {
    Isolated,
    DischargedByLiteral,
    DischargedByObligation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairUnitDefRelation {
    Covered,
    RetiredWhenDead,
    OperandSwapped,
}

impl PairMachineEffects {
    pub(crate) const ISOLATED: Self = Self {
        non_unit: PairNonUnitSurface::Isolated,
        fault: PairFaultDischarge::Isolated,
        unit_defs: PairUnitDefRelation::Covered,
    };

    pub const fn indexed_pointer_read_fold(index_operand: u16) -> Self {
        Self {
            non_unit: PairNonUnitSurface::IndexedPointerRead { index_operand },
            fault: PairFaultDischarge::Isolated,
            unit_defs: PairUnitDefRelation::Covered,
        }
    }

    pub(crate) const FAULT_DISCHARGED_BY_LITERAL: Self = Self {
        fault: PairFaultDischarge::DischargedByLiteral,
        ..Self::ISOLATED
    };

    pub(crate) const FAULT_DISCHARGED_BY_OBLIGATION: Self = Self {
        fault: PairFaultDischarge::DischargedByObligation,
        ..Self::ISOLATED
    };

    pub(crate) const DEAD_CONSUMER_UNIT_DEFS: Self = Self {
        unit_defs: PairUnitDefRelation::RetiredWhenDead,
        ..Self::ISOLATED
    };

    pub(crate) const FAULT_DISCHARGED_BY_LITERAL_DEAD_UNIT_DEFS: Self = Self {
        fault: PairFaultDischarge::DischargedByLiteral,
        unit_defs: PairUnitDefRelation::RetiredWhenDead,
        ..Self::ISOLATED
    };

    pub(crate) const FAULT_DISCHARGED_BY_OBLIGATION_DEAD_UNIT_DEFS: Self = Self {
        fault: PairFaultDischarge::DischargedByObligation,
        unit_defs: PairUnitDefRelation::RetiredWhenDead,
        ..Self::ISOLATED
    };

    pub(crate) const OPERAND_SWAPPED_UNIT_DEFS: Self = Self {
        unit_defs: PairUnitDefRelation::OperandSwapped,
        ..Self::ISOLATED
    };

    pub(crate) fn admits_producer(self, declaration: &MachineEffectDeclaration) -> bool {
        // Eliminating the literal producer removes any implicit clobbers it
        // carries (for example x86-64 `xor r, r` zero materialization clobbering
        // condition flags), so clobbers on the producer do not block folding.
        isolated_declaration(declaration)
            && declaration.alternatives.iter().all(|alternative| {
                isolated_alternative(alternative)
                    && alternative.encoded.implicit_unit_uses.is_empty()
                    && alternative.encoded.implicit_unit_defs.is_empty()
            })
    }

    pub(crate) fn admits_consumer(
        self,
        declaration: &MachineEffectDeclaration,
        rewritten: &MachineEffectDeclaration,
    ) -> bool {
        match self.non_unit {
            PairNonUnitSurface::Isolated => {
                isolated_declaration(declaration)
                    && declaration.alternatives.iter().all(|alternative| {
                        self.fault.consumer_alternative_gate(alternative)
                            && alternative.encoded.implicit_unit_uses.is_empty()
                            && self.unit_defs.defs_gate(alternative, rewritten)
                    })
            }
            PairNonUnitSurface::IndexedPointerRead { index_operand } => {
                declaration.memory == MachineMemoryEffect::ReadPointerV1
                    && declaration.memory == rewritten.memory
                    && declaration.trap == rewritten.trap
                    && declaration.barrier == rewritten.barrier
                    && declaration.call == rewritten.call
                    && declaration.cleanup == rewritten.cleanup
                    && declaration.alternatives.iter().all(|alternative| {
                        rewritten.alternatives.iter().all(|rewritten_alternative| {
                            indexed_pointer_read_matches(
                                alternative,
                                rewritten_alternative,
                                index_operand,
                            )
                        })
                    })
            }
        }
    }

    pub(crate) fn admits_consumer_obligation(self, consumer: &SelectedInstruction) -> bool {
        if self.fault != PairFaultDischarge::DischargedByObligation {
            return true;
        }
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only the 3 obligation-bearing consumer kinds discharge a fault obligation; others fail closed (`false`).
        let obligation = match consumer.kind {
            SelectedInstructionKind::WrappingRemainderI64 { obligation, .. }
            | SelectedInstructionKind::ExactDivideU64 { obligation, .. }
            | SelectedInstructionKind::SaturatingDivide { obligation, .. } => obligation,
            _ => return false,
        };
        consumer
            .provenance
            .obligations_slice()
            .contains(&obligation)
    }

    pub(crate) fn admits_dead_consumer_defs(
        self,
        consumer: &SelectedInstruction,
        function: &SelectedFunction,
    ) -> bool {
        match self.unit_defs {
            PairUnitDefRelation::RetiredWhenDead => {
                consumer.implicit_uses.is_empty()
                    && consumer
                        .implicit_defs
                        .iter()
                        .all(|unit| !implicit_unit_used(function, *unit))
            }
            PairUnitDefRelation::Covered | PairUnitDefRelation::OperandSwapped => true,
        }
    }

    pub(crate) fn admits_swapped_condition_defs(
        self,
        consumer: &SelectedInstruction,
        function: &SelectedFunction,
        block_index: usize,
        consumer_index: usize,
    ) -> bool {
        match self.unit_defs {
            PairUnitDefRelation::OperandSwapped => {
                let [left, right, ..] = consumer.operands.as_slice() else {
                    return false;
                };
                consumer.implicit_uses.is_empty()
                    && (left.virtual_register == right.virtual_register
                        || consumer.implicit_defs.iter().all(|unit| {
                            swapped_unit_readers_equality_only(
                                function,
                                block_index,
                                consumer_index,
                                *unit,
                            )
                        }))
            }
            PairUnitDefRelation::Covered | PairUnitDefRelation::RetiredWhenDead => true,
        }
    }

    pub(crate) fn admits_rewritten(self, declaration: &MachineEffectDeclaration) -> bool {
        let has_baseline = declaration.alternatives.iter().any(|alternative| {
            !matches!(
                alternative.applicability,
                MachineAlternativeApplicability::OptimizationSelected { .. }
            )
        });
        match self.non_unit {
            PairNonUnitSurface::Isolated => {
                has_baseline
                    && isolated_declaration(declaration)
                    && declaration.alternatives.iter().all(|alternative| {
                        // Optimization-selected alternatives (such as x86-64 `xor r32, r32`
                        // for `X86SelectXorZeroI64Materialization`) are only chosen post-allocation
                        // after unit-liveness proves their extra clobbers are dead; baseline
                        // alternatives emitted by selected lowering must remain clobber-free.
                        isolated_alternative(alternative)
                            && alternative.encoded.implicit_unit_uses.is_empty()
                            && (alternative.encoded.implicit_unit_clobbers.is_empty()
                                || matches!(
                                    alternative.applicability,
                                    MachineAlternativeApplicability::OptimizationSelected { .. }
                                ))
                    })
            }
            PairNonUnitSurface::IndexedPointerRead { .. } => {
                has_baseline
                    && declaration.memory == MachineMemoryEffect::ReadPointerV1
                    && declaration.alternatives.iter().all(|alternative| {
                        matches!(
                            alternative.encoded.memory,
                            MachineEncodedMemoryEffect::ReadPointerV1 { .. }
                        ) && alternative.encoded.stack == MachineEncodedStackEffect::UnchangedV1
                            && alternative.encoded.control
                                == MachineEncodedControlEffect::FallThroughV1
                            && alternative.encoded.implicit_unit_uses.is_empty()
                            && (alternative.encoded.implicit_unit_clobbers.is_empty()
                                || matches!(
                                    alternative.applicability,
                                    MachineAlternativeApplicability::OptimizationSelected { .. }
                                ))
                    })
            }
        }
    }
}

impl PairFaultDischarge {
    fn consumer_alternative_gate(self, alternative: &MachineAlternative) -> bool {
        match self {
            Self::Isolated => isolated_alternative(alternative),
            Self::DischargedByLiteral | Self::DischargedByObligation => {
                fault_discharged_alternative(alternative)
            }
        }
    }
}

impl PairUnitDefRelation {
    fn defs_gate(
        self,
        consumer: &MachineAlternative,
        rewritten: &MachineEffectDeclaration,
    ) -> bool {
        match self {
            Self::Covered | Self::OperandSwapped => implicit_defs_covered(consumer, rewritten),
            Self::RetiredWhenDead => true,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PairOperandShape {
    pub position: PairLiteralPosition,
    pub result_kind: PairOperandResult,
    pub tail: PairTailCustody,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairLiteralPosition {
    Right,
    Left,
    Sole,
}

impl PairLiteralPosition {
    pub(crate) const fn victim_operand(self) -> u16 {
        match self {
            Self::Right => 1,
            Self::Left | Self::Sole => 0,
        }
    }

    pub(crate) const fn survivor_operand(self) -> Option<u16> {
        match self {
            Self::Right => Some(0),
            Self::Left => Some(1),
            Self::Sole => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairOperandResult {
    SurvivingOperand,
    ConstantOfLiteral,
    SwappedOperand,
    LiteralRecompute,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairTailCustody {
    Bare,
    AuxiliaryUses,
    ScratchDefs,
    AuxiliaryUsesOrScratchDefs,
}

impl PairTailCustody {
    pub(crate) fn admits(self, function: &SelectedFunction, operands: &[SelectedOperand]) -> bool {
        match self {
            Self::Bare => operands.is_empty(),
            Self::AuxiliaryUses => auxiliary_uses(function, operands),
            Self::ScratchDefs => dead_scratch(function, operands),
            Self::AuxiliaryUsesOrScratchDefs => droppable_tail(function, operands),
        }
    }
}

impl PairOperandShape {
    pub(crate) const BINARY_RIGHT_LITERAL: Self = Self {
        position: PairLiteralPosition::Right,
        result_kind: PairOperandResult::SurvivingOperand,
        tail: PairTailCustody::Bare,
    };
    pub(crate) const BINARY_LEFT_LITERAL: Self = Self {
        position: PairLiteralPosition::Left,
        result_kind: PairOperandResult::SurvivingOperand,
        tail: PairTailCustody::Bare,
    };
    pub(crate) const BINARY_LEFT_LITERAL_OPERAND_SWAP: Self = Self {
        position: PairLiteralPosition::Left,
        result_kind: PairOperandResult::SwappedOperand,
        tail: PairTailCustody::Bare,
    };
    pub(crate) const UNARY_LITERAL: Self = Self {
        position: PairLiteralPosition::Sole,
        result_kind: PairOperandResult::LiteralRecompute,
        tail: PairTailCustody::Bare,
    };
    pub(crate) const BINARY_RIGHT_LITERAL_AUXILIARY_USES: Self = Self {
        position: PairLiteralPosition::Right,
        result_kind: PairOperandResult::SurvivingOperand,
        tail: PairTailCustody::AuxiliaryUses,
    };
    pub(crate) const BINARY_RIGHT_LITERAL_CONSTANT_RESULT: Self = Self {
        position: PairLiteralPosition::Right,
        result_kind: PairOperandResult::ConstantOfLiteral,
        tail: PairTailCustody::ScratchDefs,
    };
    pub(crate) const BINARY_LEFT_LITERAL_CONSTANT_RESULT: Self = Self {
        position: PairLiteralPosition::Left,
        result_kind: PairOperandResult::ConstantOfLiteral,
        tail: PairTailCustody::ScratchDefs,
    };
    pub(crate) const BINARY_LEFT_LITERAL_CONSTANT_RESULT_AUXILIARY_USES: Self = Self {
        position: PairLiteralPosition::Left,
        result_kind: PairOperandResult::ConstantOfLiteral,
        tail: PairTailCustody::AuxiliaryUses,
    };
    pub(crate) const BINARY_RIGHT_LITERAL_SCRATCH_DEFS: Self = Self {
        position: PairLiteralPosition::Right,
        result_kind: PairOperandResult::SurvivingOperand,
        tail: PairTailCustody::ScratchDefs,
    };
    pub(crate) const BINARY_LEFT_LITERAL_SCRATCH_DEFS: Self = Self {
        position: PairLiteralPosition::Left,
        result_kind: PairOperandResult::SurvivingOperand,
        tail: PairTailCustody::ScratchDefs,
    };
    pub(crate) const BINARY_RIGHT_LITERAL_AUXILIARY_USES_OR_SCRATCH_DEFS: Self = Self {
        position: PairLiteralPosition::Right,
        result_kind: PairOperandResult::SurvivingOperand,
        tail: PairTailCustody::AuxiliaryUsesOrScratchDefs,
    };
    pub(crate) const BINARY_LEFT_LITERAL_CONSTANT_RESULT_AUXILIARY_USES_OR_SCRATCH_DEFS: Self =
        Self {
            position: PairLiteralPosition::Left,
            result_kind: PairOperandResult::ConstantOfLiteral,
            tail: PairTailCustody::AuxiliaryUsesOrScratchDefs,
        };

    pub(crate) const fn victim_operand(self) -> u16 {
        self.position.victim_operand()
    }

    pub(crate) const fn survivor_operand(self) -> Option<u16> {
        self.position.survivor_operand()
    }

    pub(crate) const fn result_operand(self, result: PairResultDisposition) -> Option<u16> {
        match (self.position, result) {
            (_, PairResultDisposition::ImplicitUnits) => None,
            (PairLiteralPosition::Sole, PairResultDisposition::ScalarRegister) => Some(1),
            (
                PairLiteralPosition::Right | PairLiteralPosition::Left,
                PairResultDisposition::ScalarRegister,
            ) => Some(2),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PairImmediateBound {
    Encoding(u64),
    EncodingNonZero(u64),
    Exactly(u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SelectedInstructionPairRule {
    producer: MachineSemanticKind, // Always a literal materialization (`MaterializeI64`).
    consumer: MachineSemanticKind, // Consumer instruction semantic matched before folding.
    rewritten: MachineSemanticKind, // Replacement semantic after folding the literal in.
    operand_shape: PairOperandShape,
    immediate_bound: PairImmediateBound,
    result: PairResultDisposition,
    unit_effects: PairUnitEffects,
    machine_effects: PairMachineEffects,
}

impl SelectedInstructionPairRule {
    receipt_accessor_rows!(SelectedInstructionPairRule {
        producer: MachineSemanticKind,
        consumer: MachineSemanticKind,
        rewritten: MachineSemanticKind,
        operand_shape: PairOperandShape,
        result: PairResultDisposition,
        unit_effects: PairUnitEffects,
        machine_effects: PairMachineEffects,
    });

    pub const fn victim_operand(self) -> u16 {
        self.operand_shape.victim_operand()
    }

    pub(crate) const fn rewritten_row_roles(self) -> Option<(bool, bool)> {
        match (self.operand_shape.result_kind, self.result) {
            (PairOperandResult::SurvivingOperand, PairResultDisposition::ScalarRegister) => {
                Some((true, true))
            }
            (PairOperandResult::SurvivingOperand, PairResultDisposition::ImplicitUnits) => {
                Some((true, false))
            }
            (PairOperandResult::SwappedOperand, PairResultDisposition::ImplicitUnits) => {
                Some((true, false))
            }
            (
                PairOperandResult::ConstantOfLiteral | PairOperandResult::LiteralRecompute,
                PairResultDisposition::ScalarRegister,
            ) => Some((false, true)),
            _ => None,
        }
    }
    pub const fn admits_immediate(self, value: u64) -> bool {
        match self.immediate_bound {
            PairImmediateBound::Encoding(limit) => value <= limit,
            PairImmediateBound::EncodingNonZero(limit) => value != 0 && value <= limit,
            PairImmediateBound::Exactly(exact) => value == exact,
        }
    }

    pub(crate) fn fold_immediate(self, literal: u64) -> Option<u64> {
        Some(match self.operand_shape.result_kind {
            PairOperandResult::SurvivingOperand | PairOperandResult::SwappedOperand => literal,
            PairOperandResult::ConstantOfLiteral => {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Only SaturatingAdd folds to maximum_bits; other ConstantOfLiteral rules fold to 0.
                match self.consumer {
                    MachineSemanticKind::SaturatingAdd(carrier) => carrier.maximum_bits(),
                    _ => 0,
                }
            }
            PairOperandResult::LiteralRecompute => {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted pure literal-recompute table; unmatched kinds return None.
                match self.consumer {
                    MachineSemanticKind::CopyI64 => literal,
                    MachineSemanticKind::ZeroExtendU8 => literal & 0xFF,
                    MachineSemanticKind::ZeroExtendU16 => literal & 0xFFFF,
                    MachineSemanticKind::ZeroExtendU32 => literal & 0xFFFF_FFFF,
                    MachineSemanticKind::SignExtendI8 => (literal & 0xFF) as u8 as i8 as i64 as u64,
                    MachineSemanticKind::SignExtendI16 => {
                        (literal & 0xFFFF) as u16 as i16 as i64 as u64
                    }
                    MachineSemanticKind::SignExtendI32 => {
                        (literal & 0xFFFF_FFFF) as u32 as i32 as i64 as u64
                    }
                    _ => return None,
                }
            }
        })
    }

    pub(crate) fn matches_producer(self, kind: SelectedInstructionKind) -> bool {
        machine_semantic_kind(kind) == self.producer
    }

    pub(crate) fn matches_consumer(self, kind: SelectedInstructionKind) -> bool {
        machine_semantic_kind(kind) == self.consumer
    }

    pub(crate) fn immediate_constraint_key(
        self,
        keys: &TargetRegisterEnvironmentConstraintKeys,
    ) -> Option<RegisterConstraintKey> {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Targeted immediate-rewrite key lookup; non-immediate semantic kinds return None.
        match self.rewritten {
            MachineSemanticKind::ExactAddI64Immediate => Some(keys.add_i64_immediate),
            MachineSemanticKind::ExactSubtractI64Immediate
            | MachineSemanticKind::WrappingSubtractI64Immediate => {
                Some(keys.subtract_i64_immediate)
            }
            MachineSemanticKind::CompareI64Immediate => Some(keys.compare_i64_immediate),
            MachineSemanticKind::CompareI64Zero => Some(keys.compare_i64_zero),
            MachineSemanticKind::MaterializeI64 => Some(keys.materialize_i64),
            MachineSemanticKind::Load8 => keys.load8,
            MachineSemanticKind::AddressOffset => keys.address_offset,
            MachineSemanticKind::CopyI64 => Some(keys.copy_i64),
            _ => None,
        }
    }

    pub(crate) fn rewrite_consumer(
        self,
        kind: SelectedInstructionKind,
        immediate: u64,
        result_scalar: Option<ScalarType>,
    ) -> Option<SelectedInstructionKind> {
        let literal = selected_instructions::SelectedInt64Immediate::unsigned(immediate);
        match (self.rewritten, kind) {
            (
                MachineSemanticKind::ExactAddI64Immediate,
                SelectedInstructionKind::ExactAddI64 {
                    obligation,
                    accepted_fact,
                },
            ) => Some(SelectedInstructionKind::ExactAddI64Immediate {
                immediate: literal,
                obligation,
                accepted_fact,
            }),
            (
                MachineSemanticKind::ExactSubtractI64Immediate,
                SelectedInstructionKind::ExactSubtractI64 {
                    obligation,
                    accepted_fact,
                },
            ) => Some(SelectedInstructionKind::ExactSubtractI64Immediate {
                immediate: literal,
                obligation,
                accepted_fact,
            }),
            (
                MachineSemanticKind::WrappingSubtractI64Immediate,
                SelectedInstructionKind::WrappingSubtractI64,
            ) => Some(SelectedInstructionKind::WrappingSubtractI64Immediate { immediate: literal }),
            (MachineSemanticKind::CompareI64Immediate, SelectedInstructionKind::CompareI64) => {
                Some(SelectedInstructionKind::CompareI64Immediate { immediate: literal })
            }
            (MachineSemanticKind::CompareI64Zero, SelectedInstructionKind::CompareI64) => {
                Some(SelectedInstructionKind::CompareI64Zero)
            }
            (
                MachineSemanticKind::MaterializeI64,
                kind @ (SelectedInstructionKind::ZeroExtendU8
                | SelectedInstructionKind::ZeroExtendU16
                | SelectedInstructionKind::ZeroExtendU32
                | SelectedInstructionKind::SignExtendI8
                | SelectedInstructionKind::SignExtendI16
                | SelectedInstructionKind::SignExtendI32
                | SelectedInstructionKind::CopyI64),
            ) if machine_semantic_kind(kind) == self.consumer => {
                scalar_materialize_value(immediate, result_scalar?).map(|value| {
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            value,
                        )
                        .expect("selected immediate fits 64 bits"),
                    }
                })
            }
            (MachineSemanticKind::Load8, SelectedInstructionKind::Load8Indexed) => {
                u32::try_from(immediate)
                    .ok()
                    .map(|byte_offset| SelectedInstructionKind::Load8 { byte_offset })
            }
            (MachineSemanticKind::AddressOffset, SelectedInstructionKind::ByteViewAddress) => {
                u32::try_from(immediate)
                    .ok()
                    .map(|byte_offset| SelectedInstructionKind::AddressOffset { byte_offset })
            }
            (MachineSemanticKind::CopyI64, SelectedInstructionKind::ExactDivideU64 { .. }) => {
                Some(SelectedInstructionKind::CopyI64)
            }
            (
                MachineSemanticKind::CopyI64,
                kind @ (SelectedInstructionKind::BitwiseXorI64
                | SelectedInstructionKind::WrappingAddI64
                | SelectedInstructionKind::BitwiseAndI64
                | selected_instructions::saturating_add_or_subtract_pattern!()
                | SelectedInstructionKind::SaturatingDivide { .. }),
            ) if machine_semantic_kind(kind) == self.consumer => {
                Some(SelectedInstructionKind::CopyI64)
            }
            (
                MachineSemanticKind::MaterializeI64,
                kind @ (SelectedInstructionKind::WrappingRemainderI64 { .. }
                | SelectedInstructionKind::ExactDivideU64 { .. }
                | SelectedInstructionKind::SaturatingDivide { .. }
                | SelectedInstructionKind::SaturatingSubtract { .. }
                | SelectedInstructionKind::SaturatingAdd { .. }
                | SelectedInstructionKind::BitwiseAndI64),
            ) if machine_semantic_kind(kind) == self.consumer => {
                scalar_materialize_value(immediate, result_scalar?).map(|value| {
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            value,
                        )
                        .expect("selected immediate fits 64 bits"),
                    }
                })
            }
            _ => None,
        }
    }
}

#[cfg(test)]
#[test]
fn scalar_materialization_requires_a_known_fitting_carrier() {
    use semantic_vocabulary::{IntegerType, MachineId, ValueId, WidthParameter};
    let unsigned =
        |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
    let signed = |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Signed, bits).unwrap());
    assert_eq!(
        scalar_materialize_value(255, unsigned(8)),
        Some(IntegerValue::Unsigned(255))
    );
    assert_eq!(scalar_materialize_value(256, unsigned(8)), None);
    assert_eq!(
        scalar_materialize_value(8191, unsigned(13)),
        Some(IntegerValue::Unsigned(8191))
    );
    assert_eq!(
        scalar_materialize_value(u64::MAX, signed(32)),
        Some(IntegerValue::Signed(-1))
    );
    assert_eq!(scalar_materialize_value(128, signed(8)), None);
    assert_eq!(scalar_materialize_value(0, unsigned(128)), None);
    assert_eq!(
        scalar_materialize_value(0, ScalarType::Integer(IntegerType::address(64).unwrap())),
        None
    );
    let parameter = IntegerType::parameterized(
        IntegerSign::Unsigned,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    assert_eq!(
        scalar_materialize_value(0, ScalarType::Integer(parameter)),
        None
    );
}

#[cfg(test)]
#[test]
fn literal_fold_admits_rewritten_rejects_baseline_flag_clobber() {
    use register_environment::baseline_target_register_environment;
    use std::sync::Arc;
    use target::NativeTarget;

    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let catalog = crate::selected_rewrites::analyses::prepared_machine_effect_catalog(
        environment.target(),
        environment.constraints(),
    )
    .unwrap();
    let materialize_declaration = catalog
        .catalog()
        .declarations
        .iter()
        .find(|decl| decl.semantic == MachineSemanticKind::MaterializeI64)
        .expect("x86_64 MaterializeI64 declaration");

    // Positive: x86_64 MaterializeI64 is admitted because its baseline alternative is
    // flag-transparent and only the OptimizationSelected xor-zero alternative clobbers flags.
    assert!(PairMachineEffects::ISOLATED.admits_rewritten(materialize_declaration));

    // Negative: if a baseline (non-OptimizationSelected) alternative clobbers a unit,
    // admits_rewritten must fail closed.
    let mut bad_declaration = materialize_declaration.clone();
    let mut alternatives: Vec<_> = bad_declaration.alternatives.iter().cloned().collect();
    let baseline = alternatives
        .iter_mut()
        .find(|alt| {
            !matches!(
                alt.applicability,
                MachineAlternativeApplicability::OptimizationSelected { .. }
            )
        })
        .expect("baseline alternative");
    Arc::make_mut(baseline)
        .encoded
        .implicit_unit_clobbers
        .push(RegisterUnitId(0));
    bad_declaration.alternatives = alternatives.into();
    assert!(!PairMachineEffects::ISOLATED.admits_rewritten(&bad_declaration));
}

fn scalar_materialize_value(bits: u64, scalar: ScalarType) -> Option<IntegerValue> {
    let integer = scalar.as_integer()?;
    if integer.is_address() || integer.bits()? > 64 {
        return None;
    }
    let value = match integer.sign() {
        IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(bits)),
        IntegerSign::Signed => IntegerValue::Signed(i128::from(bits as i64)),
    };
    integer.admits(value).then_some(value)
}
