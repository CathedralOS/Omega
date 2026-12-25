// Quotient representation, operation, and adaptation catalog records for Terminal Psi.

use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct QuotientRelationIdentity {
    pub quotient_declaration: Arc<str>,
    pub quotient_type: Arc<str>,
    pub carrier_type: Arc<str>,
    pub relation: Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum QuotientPositionalRelation {
    Quotient(QuotientRelationIdentity),
    ExactEquality {
        public_type: Arc<str>,
        representative_type: Arc<str>,
    },
}

use semantic_vocabulary::{MachineId, OperationId, PlaceId, StructuralTypeId};

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TerminalQuotientCatalog {
    pub representations: Vec<TerminalQuotientRepresentation>,
    pub operations: Vec<TerminalQuotientOperation>,
    pub adaptations: Vec<TerminalQuotientAdaptation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalQuotientRepresentation {
    pub quotient: StructuralTypeId,
    pub carrier: StructuralTypeId,
    pub quotient_storage_identity: crate::TerminalIdentityIndex,
    pub carrier_storage_identity: crate::TerminalIdentityIndex,
    pub formation: QuotientRelationIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalQuotientOperation {
    pub public_machine: MachineId,
    pub representative_machine: MachineId,
    pub call: OperationId, // Call site in `public_machine` delegating to `representative_machine`.
    pub input_relations: Vec<QuotientPositionalRelation>, // Positional, aligned with the call's inputs.
    pub result_relation: QuotientPositionalRelation,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalQuotientAdaptationLicense {
    Mint, // Standalone carrier-to-quotient introduction, not tied to a catalog operation.
    Input {
        operation: u32, // Index into `TerminalQuotientCatalog::operations`.
        position: u32,  // Zero-based index into that operation's `input_relations`.
    },
    Result {
        operation: u32, // Index into `TerminalQuotientCatalog::operations`.
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalQuotientAdaptation {
    pub machine: MachineId,
    pub copy: OperationId,
    pub source: PlaceId,
    pub result: PlaceId,
    pub source_type: StructuralTypeId,
    pub result_type: StructuralTypeId,
    pub representation: u32, // Index into `TerminalQuotientCatalog::representations`.
    pub license: TerminalQuotientAdaptationLicense,
}
