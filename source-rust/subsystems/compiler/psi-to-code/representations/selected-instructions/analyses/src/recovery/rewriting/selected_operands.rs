// Operand and two-operand copy-instruction builders from register-constraint rows.

use selected_instructions::{SelectedInstruction, SelectedOperand, VirtualRegisterId};

pub fn selected_operand(
    constraint: &register_model::RegisterOperandConstraint,
    register: VirtualRegisterId,
) -> SelectedOperand {
    SelectedOperand {
        operand: constraint.operand,
        virtual_register: register,
        access: constraint.access,
        class: constraint.class,
        fixed_view: constraint.fixed_view,
        tied_to: constraint.tied_to,
        early_clobber: constraint.early_clobber,
    }
}

// Builds a two-operand copy-shaped instruction by zipping `[value, output]` onto `copy`'s
// operand constraints and preserving its implicit uses, implicit defs, and clobbers verbatim.
pub fn copy_shaped(
    id: selected_instructions::SelectedInstructionId,
    kind: selected_instructions::SelectedInstructionKind,
    copy: &register_model::RegisterInstructionConstraint,
    value: selected_instructions::VirtualRegisterId,
    output: selected_instructions::VirtualRegisterId,
    provenance: selected_instructions::SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: copy.key,
        operands: copy
            .operands
            .iter()
            .zip([value, output])
            .map(|(operand, register)| selected_operand(operand, register))
            .collect(),
        implicit_uses: copy.implicit_uses.as_slice().into(),
        implicit_defs: copy.implicit_defs.as_slice().into(),
        clobbers: copy.clobbers.as_slice().into(),
        provenance,
    }
}
