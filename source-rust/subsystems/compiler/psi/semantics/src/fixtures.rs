//! Test inputs for Psi descriptor flow and structural storage checks.

use crate::descriptor_results::{
    DescriptorDefinition, DescriptorMachine, DescriptorPlace, DescriptorPosition,
};
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalIdentityIndex,
};

impl DescriptorPlace {
    pub(crate) fn parameter(
        place: PlaceId,
        position: usize,
        access: StructuralAccess,
        structural_type: StructuralTypeId,
    ) -> Self {
        Self {
            producer: None,
            place,
            definition: DescriptorDefinition::Parameter {
                position,
                access,
                structural_type,
            },
        }
    }

    pub(crate) fn local(place: PlaceId) -> Self {
        Self {
            producer: None,
            place,
            definition: DescriptorDefinition::Local,
        }
    }

    pub(crate) fn arrival(place: PlaceId, access: StructuralAccess) -> Self {
        Self {
            producer: None,
            place,
            definition: DescriptorDefinition::Arrival { access },
        }
    }
}

impl DescriptorMachine {
    /// An entry position with no flow facts or exits. Each test supplies its own graph.
    pub(crate) fn empty(id: MachineId, entry: DescriptorPosition) -> Self {
        Self {
            id,
            returns: None,
            places: Vec::new(),
            place_types: Default::default(),
            entry,
            flow: Default::default(),
            case_constructors: Default::default(),
            zeroed_case_roots: Default::default(),
            case_successors: Default::default(),
            originations: Default::default(),
            projections: Default::default(),
            contents_queries: Default::default(),
            contents_transfers: Default::default(),
            payload_producers: Default::default(),
            payload_entry_predicates: None,
            unsigned_index_literals: Vec::new(),
            payload_scalar_definitions: Default::default(),
            payload_scalar_postconditions: Default::default(),
            payload_scalar_parameters: Default::default(),
            scalar_payload_reads: Default::default(),
            payload_edge_predicates: Default::default(),
            payload_scalar_bindings: Default::default(),
            scalar_payload_writes: Default::default(),
            payload_invalidations: Default::default(),
            private_storage: Default::default(),
            unresolved_contents_writes: Default::default(),
            indexed_call_storage: Default::default(),
            storage_derivations: Default::default(),
            calls: Default::default(),
            normal_exits: Vec::new(),
        }
    }
}

/// An unrestricted type. Tests override any ownership, lifetime or cleanup requirements.
pub(crate) fn structural_type(
    id: StructuralTypeId,
    identity: TerminalIdentityIndex,
    shape: StructuralTypeShape,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id,
        identity,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    }
}
