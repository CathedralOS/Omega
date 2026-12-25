// Captures a statically installed interrupt slot, its registrar application coordinates, and its bound callbacks.

use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalInstalledInterruptRegistration {
    pub machine: semantic_vocabulary::MachineId,
    pub operation: semantic_vocabulary::OperationId,
    pub installer: semantic_vocabulary::BoundaryMachineId,
    pub service: semantic_vocabulary::ServiceId,
    pub registrar_boundary: semantic_vocabulary::BoundaryMachineId,
    pub registrar: crate::NominalDeclarationIdentity,
    pub registrar_owner: crate::NominalDeclarationIdentity,
    pub registrar_application: Arc<str>, // Canonical applied registrar coordinate.
    pub registrar_declaring_application: Arc<str>, // Canonical declaring trait/service application.
    pub registrar_arguments: Vec<Arc<str>>,
    pub registrar_lifetimes: Vec<Arc<str>>,
    pub registrar_requirement: Arc<str>,
    pub slot_declaration: crate::NominalDeclarationIdentity,
    pub slot_commitment: [u8; 32], // 32-byte commitment authenticating the static interrupt slot descriptor.
    pub slot_encoding: Vec<u8>,    // Target-neutral encoded slot payload checked at admission.
    pub callbacks: Vec<crate::TerminalCallbackApplication>,
}
