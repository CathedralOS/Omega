// Binds a registrar operation's static machine slot to a checked callback body and its published contract.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCallbackApplication {
    pub application_index: u32, // Matches `CallbackUseDeclaration::application_index` in the declaration roster.
    pub registrar_machine: semantic_vocabulary::MachineId,
    pub registrar: semantic_vocabulary::OperationId,
    pub static_machine_ordinal: u32, // Zero-based static-machine slot ordinal on the registrar operation.
    pub requirement: std::sync::Arc<str>, // Canonical callback requirement identity satisfied by `body`.
    pub calling_owner_application: std::sync::Arc<str>, // Canonical declaring trait/owner application for the calling ABI.
    pub boundary: Option<semantic_vocabulary::BoundaryMachineId>, // Present when the registrar is a boundary machine.
    pub published_contract: [u8; 32], // 32-byte commitment of the callback's published contract.
    pub entry_admitted: bool,         // True once the callback entry has passed admission checks.
    pub body: crate::CheckedMachineDeclaration,
}
