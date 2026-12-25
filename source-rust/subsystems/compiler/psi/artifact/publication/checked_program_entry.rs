// Immutable receipt binding a checked source entry declaration to its published
// `TerminalPsiIdentity` and entry `MachineId`.

use semantic_vocabulary::MachineId;

use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CheckedProgramEntryTerminalReceipt {
    source_signature_identity: [u8; 32], // Digest of the checked source entry signature.
    source_machine_name: Box<str>,
    declaration: terminal_psi::NominalDeclarationIdentity,
    terminal_psi_identity: TerminalPsiIdentity, // Published module identity this receipt attests to.
    terminal_entry: MachineId,                  // Entry machine inside the published module.
}

impl CheckedProgramEntryTerminalReceipt {
    pub fn new(
        source_signature_identity: [u8; 32],
        source_machine_name: impl Into<Box<str>>,
        declaration: terminal_psi::NominalDeclarationIdentity,
        terminal_psi_identity: TerminalPsiIdentity,
        terminal_entry: MachineId,
    ) -> Self {
        Self {
            source_signature_identity,
            source_machine_name: source_machine_name.into(),
            declaration,
            terminal_psi_identity,
            terminal_entry,
        }
    }

    pub const fn source_signature_identity(&self) -> [u8; 32] {
        self.source_signature_identity
    }

    pub fn source_machine_name(&self) -> &str {
        &self.source_machine_name
    }

    pub const fn declaration(&self) -> &terminal_psi::NominalDeclarationIdentity {
        &self.declaration
    }

    pub const fn terminal_psi_identity(&self) -> TerminalPsiIdentity {
        self.terminal_psi_identity
    }

    pub const fn terminal_entry(&self) -> MachineId {
        self.terminal_entry
    }
}
