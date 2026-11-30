use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, SystemCallRoster,
    ValidatedPhysicalRegisterModel,
};

pub fn x86_64_linux_system_call_keys() -> Vec<RegisterConstraintKey> {
    (100..114).map(RegisterConstraintKey::system_call).collect()
}

fn roster() -> SystemCallRoster {
    SystemCallRoster {
        keys: x86_64_linux_system_call_keys(),
        arguments: ["rdi", "rsi", "rdx", "r10", "r8", "r9"],
        result: "rax",
        clobbers: &["rax", "rcx", "r11", "rflags"],
        instruction_pointer: "rip",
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
