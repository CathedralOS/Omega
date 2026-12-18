// Wire encoder and decoder for `ProviderCandidateConformance` and `ProviderInstanceRequirements` records.

use terminal_psi::{
    ProviderCandidateConformance, ProviderInstanceRequirements, ProviderParameterRefinement,
    ProviderRefinement, ProviderSignature, ProviderSignatureParameter, RequiredProviderInstance,
};

use super::CodecError;
use super::structural_signature_wire::DomainRequirement;
use super::wire::{Reader, Writer};
use super::wire_fields::{
    Access, Field, Id, Ids, Index, List, Multiplicity, Nominal, Optional, PathQualification,
    ProviderPackage, U32, wire_record,
};

wire_record! {
    InstanceRequirements: ProviderInstanceRequirements {
        template: Index,
        package: ProviderPackage,
        selecting_declaration: Optional<Nominal>,
        source_candidate_identity: Index,
        required_instances: List<RequiredInstance>,
    }
    RequiredInstance: RequiredProviderInstance {
        requirement_identity: Index,
        candidate_identity: Index,
        declaration_application: Index,
        receiving_application: Index,
        receiving_region_arguments: List<Index>,
    }
    Candidate: ProviderCandidateConformance {
        boundary: Id,
        requirement_identity: Index,
        source_requirement_identity: Index,
        declaration_application: Index,
        receiving_application: Index,
        receiving_region_arguments: List<Index>,
        provider_identity: Index,
        provider_declaration: Nominal,
        candidate_identity: Index,
        source_candidate_identity: Index,
        source_candidate_package_identity: ProviderPackage,
        candidate: Id,
        signature: Signature,
        refinement: Refinement,
    }
    Signature: ProviderSignature { parameters: List<SignatureParameter> }
    SignatureParameter: ProviderSignatureParameter {
        position: U32,
        structural_type: Id,
        multiplicity: Multiplicity,
        access: Access,
        qualifications: Ids,
        projected_qualifications: List<PathQualification>,
    }
    Refinement: ProviderRefinement {
        positional_parameters: List<ParameterRefinement>,
        required_domains: List<DomainRequirement>,
        realized_service_ceiling: Ids,
    }
    ParameterRefinement: ProviderParameterRefinement { boundary_index: U32, candidate_index: U32 }
}

pub(crate) fn encode_provider_candidate(
    writer: &mut Writer,
    candidate: &ProviderCandidateConformance,
) -> Result<(), CodecError> {
    Candidate::write(writer, candidate)
}

pub(crate) fn decode_provider_candidate(
    reader: &mut Reader<'_>,
) -> Result<ProviderCandidateConformance, CodecError> {
    Candidate::read(reader)
}
