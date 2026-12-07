use crate::selected_rewrites::analyses::machine_effects::machine_alternative_is_transparent;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    MachineAlternative, MachineBarrier, MachineCallEffect, MachineCleanupEffect,
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineMemoryEffect,
    MachineSemanticKind, MachineTrapBehavior, SelectedInstruction, SelectedInstructionKind,
    SelectedOperand,
};

use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CopiedCallOperandShape {
    CopiedUseOperand { results: CallResultRoster },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CallResultRoster {
    Empty,
    Scalar,
    Aggregate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CopiedCallOperandUnitFlow {
    CallSurfaceRetained,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CopiedCallOperandEffects {
    CallLifecycleRetained,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct CopiedCallOperandRule {
    producer: MachineSemanticKind,
    consumer: MachineSemanticKind,
    operand_shape: CopiedCallOperandShape,
    unit_flow: CopiedCallOperandUnitFlow,
    effects: CopiedCallOperandEffects,
}

declared_kind_matchers!(CopiedCallOperandRule);

impl CopiedCallOperandRule {
    const COPIED_CALL: Self = Self {
        producer: MachineSemanticKind::CopyI64,
        consumer: MachineSemanticKind::CallUnit,
        operand_shape: CopiedCallOperandShape::CopiedUseOperand {
            results: CallResultRoster::Empty,
        },
        unit_flow: CopiedCallOperandUnitFlow::CallSurfaceRetained,
        effects: CopiedCallOperandEffects::CallLifecycleRetained,
    };

    pub(crate) const COPY_CALL_UNIT: Self = Self::COPIED_CALL;
    pub(crate) const COPY_CALL_SCALAR: Self = Self {
        consumer: MachineSemanticKind::CallScalar,
        operand_shape: CopiedCallOperandShape::CopiedUseOperand {
            results: CallResultRoster::Scalar,
        },
        ..Self::COPIED_CALL
    };
    pub(crate) const COPY_CALL_AGGREGATE: Self = Self {
        consumer: MachineSemanticKind::CallAggregate,
        operand_shape: CopiedCallOperandShape::CopiedUseOperand {
            results: CallResultRoster::Aggregate,
        },
        ..Self::COPIED_CALL
    };

    pub(crate) const fn producer(self) -> MachineSemanticKind {
        self.producer
    }
    pub(crate) const fn consumer(self) -> MachineSemanticKind {
        self.consumer
    }
    pub(crate) const fn rewritten(self) -> MachineSemanticKind {
        self.consumer
    }

    fn admits_roster_shape(
        &self,
        operands: impl Iterator<Item = (u16, RegisterOperandAccess, Option<u16>, bool)>,
    ) -> bool {
        let CopiedCallOperandShape::CopiedUseOperand { results } = self.operand_shape;
        let fields: Vec<(u16, RegisterOperandAccess, Option<u16>, bool)> = operands.collect();
        let arity = fields
            .iter()
            .take_while(|(_, access, _, _)| *access == RegisterOperandAccess::Use)
            .count();
        let (arguments, results_operands) = fields.split_at(arity);
        let roster = match results {
            CallResultRoster::Empty => results_operands.is_empty(),
            CallResultRoster::Scalar => results_operands.len() == 1,
            CallResultRoster::Aggregate => {
                !results_operands.is_empty() && results_operands.len() <= 2 && !fields.is_empty()
            }
        };
        roster
            && results_operands
                .iter()
                .all(|(_, access, _, _)| *access == RegisterOperandAccess::Def)
            && fields.iter().enumerate().all(|(position, field)| {
                field.0 as usize == position && field.2.is_none() && !field.3
            })
            && !arguments
                .iter()
                .any(|(_, access, _, _)| *access != RegisterOperandAccess::Use)
    }

    pub(crate) fn admits_consumer_row(&self, row: &RegisterInstructionConstraint) -> bool {
        self.admits_roster_shape(row.operands.iter().map(|operand| {
            (
                operand.operand,
                operand.access,
                operand.tied_to,
                operand.early_clobber,
            )
        })) && row
            .operands
            .iter()
            .all(|operand| operand.fixed_view.is_some())
    }

    pub(crate) fn admits_consumer_operands(&self, operands: &[SelectedOperand]) -> bool {
        self.admits_roster_shape(operands.iter().map(|operand| {
            (
                operand.operand,
                operand.access,
                operand.tied_to,
                operand.early_clobber,
            )
        }))
    }

    pub(crate) fn admits_producer_record(&self, instruction: &SelectedInstruction) -> bool {
        match self.unit_flow {
            CopiedCallOperandUnitFlow::CallSurfaceRetained => {
                instruction.implicit_uses.is_empty()
                    && instruction.implicit_defs.is_empty()
                    && instruction.clobbers.is_empty()
                    && instruction.operands.iter().all(|operand| {
                        operand.fixed_view.is_none()
                            && operand.tied_to.is_none()
                            && !operand.early_clobber
                    })
            }
        }
    }

    pub(crate) fn admits_producer_row(&self, row: &RegisterInstructionConstraint) -> bool {
        match self.unit_flow {
            CopiedCallOperandUnitFlow::CallSurfaceRetained => {
                row.implicit_uses.is_empty()
                    && row.implicit_defs.is_empty()
                    && row.clobbers.is_empty()
            }
        }
    }

    pub(crate) fn admits_declarations(
        &self,
        producer: &MachineEffectDeclaration,
        call: &MachineEffectDeclaration,
        row: &RegisterInstructionConstraint,
    ) -> bool {
        match self.effects {
            CopiedCallOperandEffects::CallLifecycleRetained => {
                isolated_copy(producer) && retained_call(call, row)
            }
        }
    }
}

pub(crate) const COPIED_CALL_OPERAND_RULES: &[CopiedCallOperandRule] = &[
    CopiedCallOperandRule::COPY_CALL_UNIT,
    CopiedCallOperandRule::COPY_CALL_SCALAR,
    CopiedCallOperandRule::COPY_CALL_AGGREGATE,
];

declared_pair_lookup!(
    copied_call_operand_for,
    COPIED_CALL_OPERAND_RULES,
    CopiedCallOperandRule
);

pub(crate) fn declared_consumer(kind: SelectedInstructionKind) -> bool {
    COPIED_CALL_OPERAND_RULES
        .iter()
        .any(|rule| rule.matches_consumer(kind))
}

fn isolated_copy(declaration: &MachineEffectDeclaration) -> bool {
    declaration.memory == MachineMemoryEffect::NoneV1
        && declaration.trap == MachineTrapBehavior::NeverV1
        && declaration.barrier == MachineBarrier::None
        && declaration.call == MachineCallEffect::NoneV1
        && declaration.cleanup == MachineCleanupEffect::NoneV1
        && declaration
            .alternatives
            .iter()
            .all(|alternative| machine_alternative_is_transparent(alternative))
}

fn retained_call(
    declaration: &MachineEffectDeclaration,
    row: &RegisterInstructionConstraint,
) -> bool {
    let reads: Vec<u16> = row
        .operands
        .iter()
        .filter(|operand| operand.access == RegisterOperandAccess::Use)
        .map(|operand| operand.operand)
        .collect();
    let writes: Vec<u16> = row
        .operands
        .iter()
        .filter(|operand| operand.access == RegisterOperandAccess::Def)
        .map(|operand| operand.operand)
        .collect();
    declaration.memory == MachineMemoryEffect::NoneV1
        && declaration.trap == MachineTrapBehavior::NeverV1
        && declaration.barrier == MachineBarrier::Call
        && matches!(
            declaration.call,
            MachineCallEffect::InternalNormalReturnV1 { .. }
        )
        && declaration.cleanup == MachineCleanupEffect::NoneV1
        && declaration
            .alternatives
            .iter()
            .all(|alternative| call_alternative(alternative, &reads, &writes, row))
}

fn call_alternative(
    alternative: &MachineAlternative,
    reads: &[u16],
    writes: &[u16],
    row: &RegisterInstructionConstraint,
) -> bool {
    let encoded = &alternative.encoded;
    let lifecycle = match (encoded.memory, encoded.stack) {
        (
            MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                stack_pointer: memory_pointer,
                byte_count,
            },
            MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                stack_pointer,
                return_address_byte_count,
            },
        ) => {
            memory_pointer == stack_pointer
                && byte_count == return_address_byte_count
                && return_address_byte_count != 0
        }
        (MachineEncodedMemoryEffect::NoneV1, MachineEncodedStackEffect::UnchangedV1) => true,
        _ => false,
    };
    lifecycle
        && encoded.external_operand_reads == reads
        && encoded.external_operand_writes == writes
        && encoded.implicit_unit_uses == row.implicit_uses
        && encoded.implicit_unit_defs == row.implicit_defs
        && encoded.implicit_unit_clobbers == row.clobbers
        && encoded.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        && encoded.control == MachineEncodedControlEffect::DirectRelativeCallV1
}
