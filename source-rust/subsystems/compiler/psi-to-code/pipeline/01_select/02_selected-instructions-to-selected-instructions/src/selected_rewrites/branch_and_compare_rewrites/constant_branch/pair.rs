// Support module for `constant_branch`: declares the allowed
// `(compare producer, ConditionalBranch* terminator)` pairs, chooses the
// statically taken successor, and checks branch/jump effect declarations.
use register_model::RegisterInstructionConstraint;
use selected_instructions::{
    MachineAlternative, MachineBarrier, MachineCallEffect, MachineCleanupEffect,
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineMemoryEffect,
    MachineSemanticKind, MachineTrapBehavior, SelectedInstructionKind, SelectedTerminator,
};

use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;
use crate::selected_rewrites::rewrites::condition_state::{
    ConditionOperandResolution, resolved_unit_surface,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TerminatorPairUnitFlow {
    ConditionStateResolved,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TerminatorPairControlFlow {
    ConditionalResolvedToUnconditional,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct TerminatorPairRule {
    producer: MachineSemanticKind, // Reaching compare opcode (`CompareI64`, `CompareI64Immediate`, `CompareI64Zero`).
    consumer: MachineSemanticKind, // Conditional branch terminator opcode being folded.
    rewritten: MachineSemanticKind, // Always `MachineSemanticKind::Jump`.
    operand_resolution: ConditionOperandResolution, // How to extract `(left, right)` u64 values from `producer`.
    unit_flow: TerminatorPairUnitFlow, // Flag/plain implicit-unit compatibility contract.
    control: TerminatorPairControlFlow, // Conditional-to-unconditional relative branch effect contract.
}

declared_kind_matchers!(TerminatorPairRule);

impl TerminatorPairRule {
    const DECIDED_BRANCH: Self = Self {
        producer: MachineSemanticKind::CompareI64,
        consumer: MachineSemanticKind::ConditionalBranchNonZero,
        rewritten: MachineSemanticKind::Jump,
        operand_resolution: ConditionOperandResolution::TwoRegisterOperands,
        unit_flow: TerminatorPairUnitFlow::ConditionStateResolved,
        control: TerminatorPairControlFlow::ConditionalResolvedToUnconditional,
    };

    pub(crate) const COMPARE_BRANCH_NONZERO: Self = Self::DECIDED_BRANCH;
    pub(crate) const COMPARE_BRANCH_ZERO: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchZero,
        ..Self::DECIDED_BRANCH
    };
    pub(crate) const COMPARE_BRANCH_U64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchU64LessThan,
        ..Self::DECIDED_BRANCH
    };
    pub(crate) const COMPARE_BRANCH_I64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchI64LessThan,
        ..Self::DECIDED_BRANCH
    };
    pub(crate) const COMPARE_IMMEDIATE_BRANCH_NONZERO: Self = Self {
        producer: MachineSemanticKind::CompareI64Immediate,
        operand_resolution: ConditionOperandResolution::RegisterAndKindImmediate,
        ..Self::DECIDED_BRANCH
    };
    pub(crate) const COMPARE_IMMEDIATE_BRANCH_ZERO: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchZero,
        ..Self::COMPARE_IMMEDIATE_BRANCH_NONZERO
    };
    pub(crate) const COMPARE_IMMEDIATE_BRANCH_U64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchU64LessThan,
        ..Self::COMPARE_IMMEDIATE_BRANCH_NONZERO
    };
    pub(crate) const COMPARE_IMMEDIATE_BRANCH_I64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchI64LessThan,
        ..Self::COMPARE_IMMEDIATE_BRANCH_NONZERO
    };
    pub(crate) const COMPARE_ZERO_BRANCH_NONZERO: Self = Self {
        producer: MachineSemanticKind::CompareI64Zero,
        operand_resolution: ConditionOperandResolution::RegisterAndZeroBound,
        ..Self::DECIDED_BRANCH
    };
    pub(crate) const COMPARE_ZERO_BRANCH_ZERO: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchZero,
        ..Self::COMPARE_ZERO_BRANCH_NONZERO
    };
    pub(crate) const COMPARE_ZERO_BRANCH_U64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchU64LessThan,
        ..Self::COMPARE_ZERO_BRANCH_NONZERO
    };
    pub(crate) const COMPARE_ZERO_BRANCH_I64_LESS_THAN: Self = Self {
        consumer: MachineSemanticKind::ConditionalBranchI64LessThan,
        ..Self::COMPARE_ZERO_BRANCH_NONZERO
    };

    pub(crate) const fn producer(self) -> MachineSemanticKind {
        self.producer
    }
    pub(crate) const fn consumer(self) -> MachineSemanticKind {
        self.consumer
    }
    pub(crate) const fn rewritten(self) -> MachineSemanticKind {
        self.rewritten
    }
    pub(crate) const fn operand_resolution(self) -> ConditionOperandResolution {
        self.operand_resolution
    }
    pub(crate) const fn unit_flow(self) -> TerminatorPairUnitFlow {
        self.unit_flow
    }
    pub(crate) const fn control(self) -> TerminatorPairControlFlow {
        self.control
    }

    pub(crate) const fn matches_terminator(&self, terminator: &SelectedTerminator) -> bool {
        matches!(
            (self.consumer, terminator),
            (
                MachineSemanticKind::ConditionalBranchNonZero,
                SelectedTerminator::ConditionalBranch { .. }
            ) | (
                MachineSemanticKind::ConditionalBranchZero,
                SelectedTerminator::ConditionalBranchZero { .. }
            ) | (
                MachineSemanticKind::ConditionalBranchU64LessThan,
                SelectedTerminator::ConditionalBranchU64LessThan { .. }
            ) | (
                MachineSemanticKind::ConditionalBranchI64LessThan,
                SelectedTerminator::ConditionalBranchI64LessThan { .. }
            )
        )
    }

    pub(crate) fn decided_successor<'terminator>(
        &self,
        terminator: &'terminator SelectedTerminator,
        left: u64,
        right: u64,
    ) -> Option<&'terminator selected_instructions::SelectedSuccessor> {
        match (self.consumer, terminator) {
            (
                MachineSemanticKind::ConditionalBranchNonZero,
                SelectedTerminator::ConditionalBranch {
                    when_nonzero,
                    when_zero,
                    ..
                },
            ) => Some(if left != right {
                when_nonzero
            } else {
                when_zero
            }),
            (
                MachineSemanticKind::ConditionalBranchZero,
                SelectedTerminator::ConditionalBranchZero {
                    when_zero,
                    when_nonzero,
                    ..
                },
            ) => Some(if left == right {
                when_zero
            } else {
                when_nonzero
            }),
            (
                MachineSemanticKind::ConditionalBranchU64LessThan,
                SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                },
            ) => Some(if left < right {
                when_less
            } else {
                when_not_less
            }),
            (
                MachineSemanticKind::ConditionalBranchI64LessThan,
                SelectedTerminator::ConditionalBranchI64LessThan {
                    when_less,
                    when_not_less,
                    ..
                },
            ) => Some(if (left as i64) < (right as i64) {
                when_less
            } else {
                when_not_less
            }),
            _ => None,
        }
    }

    pub(crate) fn admits_unit_flow(
        &self,
        flag_uses: &[register_model::RegisterUnitId],
        plain_uses: &[register_model::RegisterUnitId],
        consumer: &selected_instructions::SelectedInstruction,
        rewritten: &RegisterInstructionConstraint,
    ) -> bool {
        match self.unit_flow() {
            TerminatorPairUnitFlow::ConditionStateResolved => {
                resolved_unit_surface(flag_uses, plain_uses, consumer, rewritten)
            }
        }
    }

    pub(crate) fn admits_declarations(
        &self,
        consumer: &MachineEffectDeclaration,
        rewritten: &MachineEffectDeclaration,
    ) -> bool {
        match self.control() {
            TerminatorPairControlFlow::ConditionalResolvedToUnconditional => {
                isolated_declaration(consumer)
                    && isolated_declaration(rewritten)
                    && consumer
                        .alternatives
                        .iter()
                        .all(|alternative| branch_alternative(alternative, true))
                    && rewritten
                        .alternatives
                        .iter()
                        .all(|alternative| branch_alternative(alternative, false))
            }
        }
    }
}

pub(crate) const TERMINATOR_PAIR_RULES: &[TerminatorPairRule] = &[
    TerminatorPairRule::COMPARE_BRANCH_NONZERO,
    TerminatorPairRule::COMPARE_BRANCH_ZERO,
    TerminatorPairRule::COMPARE_BRANCH_U64_LESS_THAN,
    TerminatorPairRule::COMPARE_BRANCH_I64_LESS_THAN,
    TerminatorPairRule::COMPARE_IMMEDIATE_BRANCH_NONZERO,
    TerminatorPairRule::COMPARE_IMMEDIATE_BRANCH_ZERO,
    TerminatorPairRule::COMPARE_IMMEDIATE_BRANCH_U64_LESS_THAN,
    TerminatorPairRule::COMPARE_IMMEDIATE_BRANCH_I64_LESS_THAN,
    TerminatorPairRule::COMPARE_ZERO_BRANCH_NONZERO,
    TerminatorPairRule::COMPARE_ZERO_BRANCH_ZERO,
    TerminatorPairRule::COMPARE_ZERO_BRANCH_U64_LESS_THAN,
    TerminatorPairRule::COMPARE_ZERO_BRANCH_I64_LESS_THAN,
];

declared_pair_lookup!(
    terminator_pair_for,
    TERMINATOR_PAIR_RULES,
    TerminatorPairRule
);

pub(crate) fn declared_consumer(kind: SelectedInstructionKind) -> bool {
    TERMINATOR_PAIR_RULES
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

fn isolated_declaration(declaration: &MachineEffectDeclaration) -> bool {
    declaration.memory == MachineMemoryEffect::NoneV1
        && declaration.trap == MachineTrapBehavior::NeverV1
        && declaration.barrier == MachineBarrier::ControlFlow
        && declaration.call == MachineCallEffect::NoneV1
        && declaration.cleanup == MachineCleanupEffect::NoneV1
}

fn branch_alternative(alternative: &MachineAlternative, conditional: bool) -> bool {
    let encoded = &alternative.encoded;
    encoded.memory == MachineEncodedMemoryEffect::NoneV1
        && encoded.stack == MachineEncodedStackEffect::UnchangedV1
        && encoded.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        && encoded.control
            == if conditional {
                MachineEncodedControlEffect::ConditionalRelativeBranchV1
            } else {
                MachineEncodedControlEffect::UnconditionalRelativeBranchV1
            }
}
