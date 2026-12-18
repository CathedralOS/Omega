// Target-architecture gate for memory-fence operations in private sequential execution.

use terminal_psi::{MemoryFenceKind, RegisterTargetApplicability};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TerminalMemoryOrderingEnvironment {
    target: RegisterTargetApplicability, // Architecture admitted for this execution's fence operations.
}

impl TerminalMemoryOrderingEnvironment {
    pub fn private_sequential(target: &str) -> Option<Self> {
        [
            RegisterTargetApplicability::X86_64,
            RegisterTargetApplicability::Aarch64,
        ]
        .into_iter()
        .find(|architecture| architecture.accepts_target_name(target))
        .map(|target| Self { target })
    }

    pub(crate) fn accepts_target(self, target: &str) -> bool {
        self.target.accepts_target_name(target)
    }

    pub(crate) fn supports(self, kind: MemoryFenceKind) -> bool {
        self.target == kind.target()
    }
}
