use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, SystemCallRoster,
    ValidatedPhysicalRegisterModel,
};

pub fn aarch64_linux_system_call_keys() -> Vec<RegisterConstraintKey> {
    (100..114).map(RegisterConstraintKey::system_call).collect()
}

fn roster() -> SystemCallRoster {
    SystemCallRoster {
        keys: aarch64_linux_system_call_keys(),
        arguments: ["x0", "x1", "x2", "x3", "x4", "x5"],
        result: "x0",
        clobbers: &["x0", "x1", "x2", "x3", "x4", "x5", "x8", "nzcv"],
        instruction_pointer: "pc",
    }
}

pub(super) fn append_constraints(
    constraints: &mut Vec<RegisterInstructionConstraint>,
    model: &ValidatedPhysicalRegisterModel,
) {
    register_model::append_system_call_constraints(constraints, model, &roster());
}

#[cfg(test)]
mod tests;
