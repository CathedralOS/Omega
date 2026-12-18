// Register constraint rows for scalar-packed memory load and store sequences on x86-64.

use register_model::{
    RegisterConstraintId, RegisterConstraintKey, RegisterInstructionConstraint,
    RegisterOperandAccess, ValidatedPhysicalRegisterModel,
};
pub const X86_64_LOAD_PACKED: RegisterConstraintKey = RegisterConstraintKey::instruction(734);
pub const X86_64_STORE_PACKED: RegisterConstraintKey = RegisterConstraintKey::instruction(735);
use crate::register_model::physical_model::GPR64;

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    let Some(flags) = model.model().view_named("condition_flags") else {
        return;
    };
    for (key, load) in [(X86_64_LOAD_PACKED, true), (X86_64_STORE_PACKED, false)] {
        constraints.push(RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands: (0..3)
                .map(|operand| {
                    // Operand 2 (and operand 1 on loads) is written before all
                    // inputs are consumed, so mark it early-clobber.
                    let writes = operand == 2 || (load && operand == 1);
                    let row = register_model::RegisterOperandConstraint::allocatable(
                        operand,
                        if writes {
                            RegisterOperandAccess::Def
                        } else {
                            RegisterOperandAccess::Use
                        },
                        GPR64,
                    );
                    if writes {
                        super::early_clobber(row)
                    } else {
                        row
                    }
                })
                .collect(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: flags.units.clone(),
        });
    }
}
