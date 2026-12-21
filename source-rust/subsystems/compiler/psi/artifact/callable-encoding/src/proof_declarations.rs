// Encodes and decodes proposition declarations, binders, evidence applications,
// and scalar predicate definitions named by a callable.
use terminal_psi::{
    EvidenceInterfaceIdentity, EvidenceProjectionIdentity, EvidenceRequirementIdentity,
    MathematicalPredicateBody, PropositionApplicationIdentity, PropositionBinderArgumentIdentity,
    PropositionBinderArgumentKind, PropositionBinderDeclaration, PropositionBinderKind,
    PropositionDeclaration, PropositionEvidence, ScalarPredicateDefinition, TerminalIdentityIndex,
};

use super::CodecError;
use super::wire::{Reader, Writer};
use crate::fields::{Field, Id, Index, List, Optional, Proposition, Text, wire_enum, wire_record};

wire_record! {
    ScalarPredicate: ScalarPredicateDefinition {
        declaration: Index,
        type_parameters: List<crate::fields::U32>,
        parameters: List<crate::signatures::Declaration>,
        body: PredicateBody,
    }
    Declaration: PropositionDeclaration {
        id: Id,
        name: Text,
        binders: List<Binder>,
        parameter_types: List<Text>,
        evidence: Evidence,
    }
    Binder: PropositionBinderDeclaration { name: Text, kind: BinderKind }
    Application: PropositionApplicationIdentity {
        id: Id,
        declaration: Id,
        binder_arguments: List<BinderArgument>,
        arguments: List<Text>,
        evidence_interface: Optional<Interface>,
    }
    Projection: EvidenceProjectionIdentity {
        term: Id,
        declaring_trait_identity: Index,
        declaring_trait_arguments: List<Text>,
        requirement_identity: Index,
    }
    Interface: EvidenceInterfaceIdentity {
        trait_identity: Index,
        arguments: List<Text>,
        requirements: List<Requirement>,
    }
    Requirement: EvidenceRequirementIdentity {
        declaring_trait_identity: Index,
        declaring_trait_arguments: List<Text>,
        requirement_identity: Index,
    }
}

wire_enum! {
    PredicateBody: MathematicalPredicateBody, "MathematicalPredicateBody" {
        1 => Proposition(body: Proposition),
        2 => TypeParameter(slot: crate::fields::U32),
    }
    BinderKind: PropositionBinderKind, "PropositionBinderKind" {
        1 => Type,
        2 => Const { type_identity: Index },
        3 => Machine,
    }
    Evidence: PropositionEvidence, "PropositionEvidence" {
        1 => FactOnly,
        2 => Witness { evidence_type: Text },
    }
    ArgumentKind: PropositionBinderArgumentKind, "PropositionBinderArgumentKind" {
        1 => Type,
        2 => Const,
        3 => Machine,
    }
}

// Tag 0 carries a direct TerminalIdentityIndex; tag 1 carries an
// EvidenceProjectionIdentity and restores identity to ABSENT on decode because
// the argument is identified by projection rather than a direct table index.
pub struct BinderArgument;
impl Field<PropositionBinderArgumentIdentity> for BinderArgument {
    fn write(
        writer: &mut Writer,
        value: &PropositionBinderArgumentIdentity,
    ) -> Result<(), CodecError> {
        ArgumentKind::write(writer, &value.kind)?;
        match &value.evidence_projection {
            None => {
                writer.u8(0);
                writer.u32(value.identity.0);
                Ok(())
            }
            Some(projection) => {
                writer.u8(1);
                Projection::write(writer, projection)
            }
        }
    }
    fn read(reader: &mut Reader<'_>) -> Result<PropositionBinderArgumentIdentity, CodecError> {
        let kind = ArgumentKind::read(reader)?;
        let (identity, evidence_projection) = match reader.u8()? {
            0 => (TerminalIdentityIndex(reader.u32()?), None),
            1 => (
                TerminalIdentityIndex::ABSENT,
                Some(Projection::read(reader)?),
            ),
            tag => return Err(CodecError::InvalidTag("PropositionBinderArgument", tag)),
        };
        Ok(PropositionBinderArgumentIdentity {
            kind,
            identity,
            evidence_projection,
        })
    }
}
