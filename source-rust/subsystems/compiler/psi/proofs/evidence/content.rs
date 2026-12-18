// Content-conservation claims, partition compositions, custody lineages, and place remapping.

use crate::StructuralPlaceDeclaration;
use semantic_vocabulary::{
    ClaimId, ContentAlgebra, ContentConservation, ContentProjectionIdentity,
    ContentStructuralPlace, OperationId,
};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClaimContentProjection {
    pub projection: ContentProjectionIdentity,
    pub algebra: ContentAlgebra,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentEntryClaim {
    pub claim: ClaimId,
    pub input: ContentStructuralPlace,
    pub projections: Vec<ClaimContentProjection>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContentIdentityReshuffle {
    pub claim: ClaimId,
    pub input: ContentStructuralPlace,
    pub output: ContentStructuralPlace,
    pub projections: Vec<ClaimContentProjection>,
}

impl ContentIdentityReshuffle {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentSubstitution<T> {
    pub source: T,
    pub target: T,
}

pub type ContentPlaceSubstitution = ContentSubstitution<ContentStructuralPlace>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentPartitionComposition {
    pub producer_operation: OperationId,
    pub source_report_fingerprint: u64,
    pub source_structural_places: Vec<StructuralPlaceDeclaration>,
    pub source: ContentConservation,
    pub input_claims: Vec<ClaimId>,
    pub substitutions: Vec<ContentPlaceSubstitution>,
    pub derived: ContentConservation,
}

impl ContentPartitionComposition {}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentClaimProjection {
    pub claim: ClaimId,
    pub projection: ContentProjectionIdentity,
    pub subject: ContentStructuralPlace,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentTransformationDerivation {
    pub conservation: ContentConservation,
    pub lineage_roots: Vec<ClaimId>,
    pub ancestry: Vec<ContentLineageStep>,
    pub inputs: Vec<ContentClaimProjection>,
    pub outputs: Vec<ContentClaimProjection>,
    pub custody: ContentTransformationCustody,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ContentTransformationCustody {
    Derived,
    Boundary {
        requirements: Vec<ContentBoundaryBodyRequirement>,
        addresses: Vec<ContentBackingAddressTransport>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentBoundaryBodyRequirement {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub guarantee: crate::ContentConservationGuarantee,
    pub substitutions: Vec<ContentBodyProjectionSubstitution>,
}

pub type ContentBodyProjectionSubstitution = ContentSubstitution<semantic_vocabulary::ContentTerm>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentBackingAddressTransport {
    pub input: ContentClaimAddress,
    pub output: ContentClaimAddress,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentClaimAddress {
    pub claim: ClaimId,
    pub subject: ContentStructuralPlace,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ContentLineageStep {
    pub producer_operation: OperationId,
    pub inputs: Vec<ClaimId>,
    pub outputs: Vec<ClaimId>,
}

impl ContentTransformationDerivation {
    pub fn map_places(
        &mut self,
        map: &mut impl FnMut(semantic_vocabulary::PlaceId) -> semantic_vocabulary::PlaceId,
    ) {
        fn map_term_in_place(
            value: &mut semantic_vocabulary::ContentTerm,
            map: &mut impl FnMut(semantic_vocabulary::PlaceId) -> semantic_vocabulary::PlaceId,
        ) {
            match value {
                semantic_vocabulary::ContentTerm::Projection { subject, .. } => {
                    subject.root = map(subject.root);
                }
                semantic_vocabulary::ContentTerm::Separate(children) => {
                    for child in children.iter_mut() {
                        map_term_in_place(child, map);
                    }
                    if children.len() > 1 && !children.is_sorted() {
                        children.sort_unstable();
                    }
                }
            }
        }
        let mut left = self.conservation.left().clone();
        let mut right = self.conservation.right().clone();
        map_term_in_place(&mut left, map);
        map_term_in_place(&mut right, map);
        self.conservation =
            ContentConservation::new(self.conservation.algebra().clone(), left, right);
        for binding in self.inputs.iter_mut().chain(&mut self.outputs) {
            binding.subject.root = map(binding.subject.root);
        }
        if let ContentTransformationCustody::Boundary {
            requirements,
            addresses,
        } = &mut self.custody
        {
            for requirement in requirements.iter_mut() {
                for substitution in &mut requirement.substitutions {
                    map_term_in_place(&mut substitution.target, map);
                }
                if requirement.substitutions.len() > 1 && !requirement.substitutions.is_sorted() {
                    requirement.substitutions.sort_unstable();
                }
            }
            if requirements.len() > 1 && !requirements.is_sorted() {
                requirements.sort_unstable();
            }
            for address in addresses.iter_mut() {
                address.input.subject.root = map(address.input.subject.root);
                address.output.subject.root = map(address.output.subject.root);
            }
            if addresses.len() > 1 && !addresses.is_sorted() {
                addresses.sort_unstable();
            }
        }
        // Re-sort after remapping roots because place remapping can permute canonical ordering.
        if self.inputs.len() > 1 && !self.inputs.is_sorted() {
            self.inputs.sort_unstable();
        }
        if self.outputs.len() > 1 && !self.outputs.is_sorted() {
            self.outputs.sort_unstable();
        }
    }
}
