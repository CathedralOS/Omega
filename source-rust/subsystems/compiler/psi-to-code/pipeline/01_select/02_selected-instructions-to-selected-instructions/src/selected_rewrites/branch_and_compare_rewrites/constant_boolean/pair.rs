// Support module for `constant_boolean`: declares the allowed
// `(compare producer, MaterializeBoolean* consumer)` pairs, evaluates their
// constant outcomes, and checks isolated machine effect declarations.
use register_model::{RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::{
    MachineAlternative, MachineEffectDeclaration, MachineEncodedControlEffect,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, SelectedInstruction, SelectedInstructionKind,
};
use semantic_vocabulary::IntegerValue;

use crate::selected_rewrites::analyses::machine_effects::{
    machine_alternative_is_transparent, machine_semantic_kind,
};
use crate::selected_rewrites::rewrites::condition_state::{
    ConditionOperandResolution, resolved_unit_surface,
};
use crate::selected_rewrites::rewrites::operand_probes::isolated_declaration;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConditionMaterializationUnitFlow {
    ConditionStateResolved,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ConditionMaterializationEffects {
    Isolated,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ConditionMaterializationRule {
    producer: MachineSemanticKind, // Reaching compare opcode (`CompareI64`, `CompareI64Immediate`, `CompareI64Zero`).
    consumer: MachineSemanticKind, // Flag-reading `MaterializeBoolean*` opcode being folded.
    operand_resolution: ConditionOperandResolution, // How to extract `(left, right)` u64 values from `producer`.
    unit_flow: ConditionMaterializationUnitFlow, // Flag/plain implicit-unit compatibility contract.
    effects: ConditionMaterializationEffects,    // Required machine-effect isolation contract.
}

declared_kind_matchers!(ConditionMaterializationRule);

impl ConditionMaterializationRule {
    const DECIDED_MATERIALIZATION: Self = Self {
        producer: MachineSemanticKind::CompareI64,
        consumer: MachineSemanticKind::MaterializeBooleanEqual,
        operand_resolution: ConditionOperandResolution::TwoRegisterOperands,
        unit_flow: ConditionMaterializationUnitFlow::ConditionStateResolved,
        effects: ConditionMaterializationEffects::Isolated,
    };

    pub(crate) const COMPARE_EQUAL: Self = Self::DECIDED_MATERIALIZATION;
    pub(crate) const COMPARE_U64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanU64LessThan,
        ..Self::DECIDED_MATERIALIZATION
    };
    pub(crate) const COMPARE_I64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanI64LessThan,
        ..Self::DECIDED_MATERIALIZATION
    };
    pub(crate) const COMPARE_U64_LESS_OR_EQUAL: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanU64LessOrEqual,
        ..Self::DECIDED_MATERIALIZATION
    };
    pub(crate) const COMPARE_I64_LESS_OR_EQUAL: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanI64LessOrEqual,
        ..Self::DECIDED_MATERIALIZATION
    };
    pub(crate) const COMPARE_IMMEDIATE_EQUAL: Self = Self {
        producer: MachineSemanticKind::CompareI64Immediate,
        operand_resolution: ConditionOperandResolution::RegisterAndKindImmediate,
        ..Self::DECIDED_MATERIALIZATION
    };
    pub(crate) const COMPARE_IMMEDIATE_U64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanU64LessThan,
        ..Self::COMPARE_IMMEDIATE_EQUAL
    };
    pub(crate) const COMPARE_IMMEDIATE_I64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanI64LessThan,
        ..Self::COMPARE_IMMEDIATE_EQUAL
    };
    pub(crate) const COMPARE_IMMEDIATE_U64_LESS_OR_EQUAL: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanU64LessOrEqual,
        ..Self::COMPARE_IMMEDIATE_EQUAL
    };
    pub(crate) const COMPARE_IMMEDIATE_I64_LESS_OR_EQUAL: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanI64LessOrEqual,
        ..Self::COMPARE_IMMEDIATE_EQUAL
    };
    pub(crate) const COMPARE_ZERO_EQUAL: Self = Self {
        producer: MachineSemanticKind::CompareI64Zero,
        operand_resolution: ConditionOperandResolution::RegisterAndZeroBound,
        ..Self::DECIDED_MATERIALIZATION
    };
    pub(crate) const COMPARE_ZERO_U64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanU64LessThan,
        ..Self::COMPARE_ZERO_EQUAL
    };
    pub(crate) const COMPARE_ZERO_I64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanI64LessThan,
        ..Self::COMPARE_ZERO_EQUAL
    };
    pub(crate) const COMPARE_ZERO_U64_LESS_OR_EQUAL: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanU64LessOrEqual,
        ..Self::COMPARE_ZERO_EQUAL
    };
    pub(crate) const COMPARE_ZERO_I64_LESS_OR_EQUAL: Self = Self {
        consumer: MachineSemanticKind::MaterializeBooleanI64LessOrEqual,
        ..Self::COMPARE_ZERO_EQUAL
    };

    pub(crate) const fn producer(self) -> MachineSemanticKind {
        self.producer
    }
    pub(crate) const fn consumer(self) -> MachineSemanticKind {
        self.consumer
    }
    pub(crate) const fn rewritten(self) -> MachineSemanticKind {
        MachineSemanticKind::MaterializeI64
    }
    pub(crate) const fn operand_resolution(self) -> ConditionOperandResolution {
        self.operand_resolution
    }

    #[inline]
    pub(crate) fn decided_value(&self, left: u64, right: u64) -> IntegerValue {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Declared consumers are strictly the 5 MaterializeBoolean* kinds.
        let holds = match self.consumer {
            MachineSemanticKind::MaterializeBooleanEqual => left == right,
            MachineSemanticKind::MaterializeBooleanNotEqual => left != right,
            MachineSemanticKind::MaterializeBooleanU64LessThan => left < right,
            MachineSemanticKind::MaterializeBooleanI64LessThan => (left as i64) < (right as i64),
            MachineSemanticKind::MaterializeBooleanU64LessOrEqual => left <= right,
            MachineSemanticKind::MaterializeBooleanI64LessOrEqual => {
                (left as i64) <= (right as i64)
            }
            _ => unreachable!("declared consumers are the materialization kinds"),
        };
        IntegerValue::Unsigned(holds as u128)
    }

    pub(crate) fn admits_unit_flow(
        &self,
        flag_uses: &[RegisterUnitId],
        plain_uses: &[RegisterUnitId],
        consumer: &SelectedInstruction,
        rewritten: &RegisterInstructionConstraint,
    ) -> bool {
        match self.unit_flow {
            ConditionMaterializationUnitFlow::ConditionStateResolved => {
                resolved_unit_surface(flag_uses, plain_uses, consumer, rewritten)
            }
        }
    }

    pub(crate) fn admits_declarations(
        &self,
        flag_universe: &[RegisterUnitId],
        consumer: &MachineEffectDeclaration,
        rewritten: &MachineEffectDeclaration,
    ) -> bool {
        match self.effects {
            ConditionMaterializationEffects::Isolated => {
                isolated_declaration(consumer)
                    && isolated_declaration(rewritten)
                    && consumer
                        .alternatives
                        .iter()
                        .all(|alternative| materialization_alternative(alternative, flag_universe))
                    && rewritten
                        .alternatives
                        .iter()
                        .all(|alternative| machine_alternative_is_transparent(alternative))
            }
        }
    }
}

pub(crate) const CONDITION_MATERIALIZATION_RULES: &[ConditionMaterializationRule] = &[
    ConditionMaterializationRule::COMPARE_EQUAL,
    ConditionMaterializationRule::COMPARE_U64_LESS_THAN,
    ConditionMaterializationRule::COMPARE_I64_LESS_THAN,
    ConditionMaterializationRule::COMPARE_U64_LESS_OR_EQUAL,
    ConditionMaterializationRule::COMPARE_I64_LESS_OR_EQUAL,
    ConditionMaterializationRule::COMPARE_IMMEDIATE_EQUAL,
    ConditionMaterializationRule::COMPARE_IMMEDIATE_U64_LESS_THAN,
    ConditionMaterializationRule::COMPARE_IMMEDIATE_I64_LESS_THAN,
    ConditionMaterializationRule::COMPARE_IMMEDIATE_U64_LESS_OR_EQUAL,
    ConditionMaterializationRule::COMPARE_IMMEDIATE_I64_LESS_OR_EQUAL,
    ConditionMaterializationRule::COMPARE_ZERO_EQUAL,
    ConditionMaterializationRule::COMPARE_ZERO_U64_LESS_THAN,
    ConditionMaterializationRule::COMPARE_ZERO_I64_LESS_THAN,
    ConditionMaterializationRule::COMPARE_ZERO_U64_LESS_OR_EQUAL,
    ConditionMaterializationRule::COMPARE_ZERO_I64_LESS_OR_EQUAL,
];

declared_pair_lookup!(
    condition_materialization_for,
    CONDITION_MATERIALIZATION_RULES,
    ConditionMaterializationRule
);

pub(crate) fn declared_consumer(kind: SelectedInstructionKind) -> bool {
    CONDITION_MATERIALIZATION_RULES
        .iter()
        .any(|rule| rule.matches_consumer(kind))
}

pub(crate) fn declared_producers() -> impl Iterator<Item = MachineSemanticKind> {
    [
        MachineSemanticKind::CompareI64,
        MachineSemanticKind::CompareI64Immediate,
        MachineSemanticKind::CompareI64Zero,
    ]
    .into_iter()
}

fn materialization_alternative(
    alternative: &MachineAlternative,
    flag_universe: &[RegisterUnitId],
) -> bool {
    let encoded = &alternative.encoded;
    encoded.memory == MachineEncodedMemoryEffect::NoneV1
        && encoded.stack == MachineEncodedStackEffect::UnchangedV1
        && encoded.trap == MachineEncodedTrapBehavior::NeverV1
        && encoded.control == MachineEncodedControlEffect::FallThroughV1
        && !encoded.implicit_unit_uses.is_empty()
        && encoded
            .implicit_unit_uses
            .iter()
            .all(|unit| flag_universe.contains(unit))
        && encoded.implicit_unit_defs.is_empty()
        && encoded.implicit_unit_clobbers.is_empty()
}
