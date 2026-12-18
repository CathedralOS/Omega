// Classifies each `NativeTarget` architecture as either register-based or stack-based (`MachineModel`) for lowering.

use crate::{Architecture, NativeTarget};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineModel {
    Register,
    Stack,
}

impl NativeTarget {
    pub const fn machine_model(self) -> MachineModel {
        match self.architecture {
            Architecture::X86_64
            | Architecture::Aarch64
            | Architecture::Riscv64
            | Architecture::Alpha => MachineModel::Register,
            Architecture::Wasm32 | Architecture::Wasm64 => MachineModel::Stack,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operand_model_is_independent_of_host_abi_and_word_size() {
        assert_eq!(
            NativeTarget::alpha_bootstrap().machine_model(),
            MachineModel::Register
        );
        for target in NativeTarget::hosted_targets() {
            assert_eq!(target.machine_model(), MachineModel::Register);
        }
        for target in [
            NativeTarget::wasm32_freestanding(),
            NativeTarget::wasm32_wasi(),
            NativeTarget::wasm32_wasi_p2(),
            NativeTarget::wasm64_freestanding(),
            NativeTarget::wasm64_wasi(),
        ] {
            assert_eq!(target.machine_model(), MachineModel::Stack);
        }
    }
}
