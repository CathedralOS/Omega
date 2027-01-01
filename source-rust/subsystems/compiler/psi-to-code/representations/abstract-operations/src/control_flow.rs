// We define `AbstractFunction`, `AbstractBlock`, and successor edge records,
// including fail-closed arrival parameter lookup across function entry and
// non-entry blocks.

use crate::{AbstractFunctionResult, AbstractOperation, AbstractParameter, ValueBinding};
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, PlaceId, ScalarType, ServiceId, StructuralCaseId, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    EntryClaim, StructuralParameterDeclaration as ParameterDeclaration,
    structural_parameter_position,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractFunction {
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>,
    pub entry: BlockId,
    pub parameters: std::sync::Arc<[AbstractParameter]>, // Runtime values supplied by the caller in declared Terminal Psi order.
    pub structural_parameters: std::sync::Arc<[ParameterDeclaration]>,
    pub result: AbstractFunctionResult,
    pub entry_claims: std::sync::Arc<[EntryClaim]>, // Generic live claims supplied by the caller/root installation.
    pub block_entry_claims: std::sync::Arc<[EntryClaim]>, // Block-local names that continue owned incoming claims by typed path.
    pub published_service_ceiling: std::sync::Arc<[ServiceId]>, // Verified service ceiling retained for realization and audit.
    /// Blocks own their operation sequences; there is no second flat partition to reconstruct.
    /// Canonical order is strictly increasing block identity.
    pub blocks: Vec<AbstractBlock>,
    pub place_facts: std::sync::Arc<[crate::PlaceFact]>,
    pub inlined_origins: crate::InlinedProvenanceOrigins,
    /// Sorted, deduplicated `ValueId`s whose Terminal Psi declaration carries `ScalarSecrecy::Secret`.
    pub secret_values: std::sync::Arc<[ValueId]>,
}

macro_rules! structural_parameter_accessor {
    ($name:ty) => {
        impl $name {
            pub fn structural_parameter(&self, place: PlaceId) -> Option<&ParameterDeclaration> {
                ParameterDeclaration::find_by_place(&self.structural_parameters, place)
            }
        }
    };
}

structural_parameter_accessor!(AbstractFunction);

impl AbstractFunction {
    pub fn has_secret_values(&self) -> bool {
        !self.secret_values.is_empty()
    }

    pub fn is_secret_value(&self, value: ValueId) -> bool {
        self.secret_values.binary_search(&value).is_ok()
    }

    pub fn place_fact(&self, place: PlaceId) -> Option<&crate::PlaceFact> {
        self.place_facts
            .binary_search_by_key(&place, |entry| entry.place)
            .ok()
            .map(|index| &self.place_facts[index])
    }

    pub fn operations(&self) -> impl Iterator<Item = &AbstractOperation> {
        self.blocks.iter().flat_map(|block| &block.operations)
    }

    pub fn block(&self, block: BlockId) -> Option<&AbstractBlock> {
        if let Some(index) = (block.get() as usize).checked_sub(1)
            && let Some(entry) = self.blocks.get(index)
            && entry.block == block
        {
            return Some(entry);
        }
        self.blocks
            .binary_search_by_key(&block, |entry| entry.block)
            .ok()
            .map(|index| &self.blocks[index])
    }

    pub fn block_structural_parameters(&self) -> impl Iterator<Item = &ParameterDeclaration> + '_ {
        self.blocks
            .iter()
            .flat_map(|entry| &entry.structural_parameters)
    }

    pub fn block_structural_parameter(&self, place: PlaceId) -> Option<&ParameterDeclaration> {
        self.block_structural_parameters()
            .find(|parameter| parameter.place == place)
    }

    pub fn arrival_parameter(&self, place: PlaceId) -> Option<&ParameterDeclaration> {
        let entrance = (None, self.structural_parameters.as_ref());
        let blocks = self
            .blocks
            .iter()
            .map(|block| (Some(block.block), block.structural_parameters.as_slice()));
        let mut found = None;
        for (owner, parameters) in std::iter::once(entrance).chain(blocks) {
            let Some(position) = structural_parameter_position(parameters, place) else {
                continue;
            };
            let parameter = &parameters[position];
            if found.is_some()
                || owner.is_some_and(|block| {
                    block == self.entry || parameter.position as usize != position
                })
                || structural_parameter_position(&parameters[position + 1..], place).is_some()
            {
                return None;
            }
            found = Some(parameter);
        }
        found
    }
}

structural_parameter_accessor!(AbstractBlock);

/// One basic block, including its final control-transfer operation.
/// Consumers reject missing or interior terminators; no offset table can assign
/// an operation to a different block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractBlock {
    pub block: BlockId,
    pub structural_parameters: Vec<ParameterDeclaration>,
    pub parameters: Vec<AbstractParameter>, // Scalar parameters in canonical Terminal Psi declaration order.
    pub operations: Vec<AbstractOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractSuccessor {
    pub psi_edge: EdgeId,
    pub target: BlockId,
    pub bindings: Vec<ValueBinding>,
    pub structural_bindings: Vec<AbstractStructuralBinding>,
    pub cleanup_actions: Vec<terminal_psi::TerminalAffineCleanupAction>, // Exact Terminal Psi cleanup order for this conditional edge.
}

pub use operation_operands::values::AbstractStructuralBinding;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractStructuralCaseSuccessor {
    pub psi_edge: EdgeId,
    pub target: BlockId,
    pub case: StructuralCaseId,
    pub payloads: Vec<AbstractStructuralCasePayloadBinding>,
    pub structural_bindings: Vec<AbstractStructuralBinding>,
    pub cleanup_actions: Vec<terminal_psi::TerminalAffineCleanupAction>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AbstractStructuralCasePayloadBinding {
    pub parameter: ValueId,
    pub field: semantic_vocabulary::StructuralFieldId,
    pub scalar_type: ScalarType,
}

impl AbstractSuccessor {
    pub fn structural_binding(&self, parameter: PlaceId) -> Option<&AbstractStructuralBinding> {
        self.structural_bindings
            .iter()
            .find(|binding| binding.parameter == parameter)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};

    #[test]
    fn arrival_parameters_require_one_owner_and_a_valid_block_position() {
        let place = |number| PlaceId::new(number).unwrap();
        assert!(PlaceId::new(0).is_none());
        let parameter = |number, position| ParameterDeclaration {
            place: place(number),
            position,
            structural_type: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::SharedBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        let block = |number, structural_parameters| AbstractBlock {
            block: BlockId::new(number).unwrap(),
            structural_parameters,
            parameters: Vec::new(),
            operations: Vec::new(),
        };
        let mut function = AbstractFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([parameter(10, 0)]),
            result: AbstractFunctionResult::Unit,
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
            blocks: vec![
                block(1, vec![parameter(20, 0)]),
                block(2, vec![parameter(30, 0), parameter(40, 1)]),
                block(5, vec![parameter(50, 1)]),
            ],
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            secret_values: Default::default(),
        };
        assert_eq!(
            function.arrival_parameter(place(10)),
            Some(&function.structural_parameters[0])
        );
        assert_eq!(
            function.arrival_parameter(place(40)),
            Some(&function.blocks[1].structural_parameters[1])
        );
        for missing in [20, 50, 60] {
            assert!(function.arrival_parameter(place(missing)).is_none());
        }
        function.blocks[2].structural_parameters[0] = parameter(30, 0);
        assert!(function.arrival_parameter(place(30)).is_none());
        function.structural_parameters = std::sync::Arc::from([parameter(10, 0), parameter(40, 1)]);
        assert!(function.arrival_parameter(place(40)).is_none());
        function.structural_parameters =
            std::sync::Arc::from([parameter(10, 0), parameter(40, 1), parameter(10, 2)]);
        assert!(function.arrival_parameter(place(10)).is_none());
    }
}
