// We declare the Linux AArch64 supervisor-call (`svc #0`) constraint roster
// (keys `100..114`), mapping up to six fixed argument registers (`x0..x5`), the
// `x0` result register, the syscall-number/flag clobber set (`x0..x5`, `x8`,
// `nzcv`), and `pc` into `register_model::append_system_call_constraints`.

// Only Linux AArch64 uses direct kernel syscall constraints here; macOS and
// Windows ARM64 route OS services through foreign-call bindings instead.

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
