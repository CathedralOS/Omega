// Captures a statically installed interrupt slot, its registrar application coordinates, and its bound callbacks.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalInstalledInterruptRegistration {
    pub machine: semantic_vocabulary::MachineId,
    pub operation: semantic_vocabulary::OperationId,
    pub installer: semantic_vocabulary::BoundaryMachineId,
    pub service: semantic_vocabulary::ServiceId,
    pub registrar_boundary: semantic_vocabulary::BoundaryMachineId,
    pub registrar: crate::NominalDeclarationIdentity,
    pub registrar_owner: crate::NominalDeclarationIdentity,
    pub registrar_application: String, // Canonical applied registrar coordinate.
    pub registrar_declaring_application: String, // Canonical declaring trait/service application.
    pub registrar_arguments: Vec<String>,
    pub registrar_lifetimes: Vec<String>,
    pub registrar_requirement: String,
    pub slot_declaration: crate::NominalDeclarationIdentity,
    pub slot_commitment: [u8; 32], // 32-byte commitment authenticating the static interrupt slot descriptor.
    pub slot_encoding: Vec<u8>,    // Target-neutral encoded slot payload checked at admission.
    pub callbacks: Vec<crate::TerminalCallbackApplication>,
}
