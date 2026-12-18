// We define the Linux x86-64 `syscall` register-constraint roster and append
// its 14 numbered rows (keys 100..114) into the x86-64 constraint catalog.
// Unlike the System V user-space calling convention, the Linux kernel ABI
// passes the fourth argument in `r10` instead of `rcx` because the `syscall`
// instruction overwrites `rcx` with the saved `rip` and `r11` with `rflags`.
// The result returns in `rax`, and `rax`, `rcx`, `r11`, and `rflags` are
// clobbered across the transition.
//
// `tests.rs` alongside this file verifies that the appended rows preserve
// those exact arguments, results, and clobbers under catalog validation.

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
