// Defines the CFG, SSA value, effect-link, work-settlement, and ownership-event carriers that form a `PsiOptimizationFunction`.

use super::MachineId;
use super::{
    AbstractFunctionResult, AbstractOperation, BlockId, ClaimId, ContentEntryClaim, EdgeId,
    EntryClaim, EvidenceContractLane, IntegerValue, MachineContract, ObligationId, OperationId,
    PlaceId, ServiceId, StructuralParameterDeclaration, StructuralPlaceDeclaration,
    StructuralTypeId, TerminalAffineCleanupAction, ValueBinding, ValueId,
};
pub use operation_evidence::provenance::{
    EffectLink, OwnershipEvent, PsiProvenance, ValueDefinition, ValueDefinitionSite, WorkSettlement,
};
use semantic_vocabulary::StructuralPlaceKind;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueUse {
    pub value: ValueId,
    pub block: BlockId,
    pub node: u32, // Zero-based index within `block.nodes`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationEdge {
    pub psi_edge: EdgeId,
    pub target: BlockId,
    pub bindings: Vec<ValueBinding>,
    pub structural_bindings: Vec<abstract_operations::AbstractStructuralBinding>,
    pub cleanup_actions: Vec<TerminalAffineCleanupAction>,
    pub provenance: Vec<PsiProvenance>,
    pub work: Vec<WorkSettlement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizationFact {
    OperationObligationReference {
        obligation: ObligationId,
        support: OperationId,
    },
    BooleanConstant {
        value: ValueId,
        constant: bool,
        support: OperationId,
    },
    IntegerConstant {
        value: ValueId,
        constant: IntegerValue,
        support: OperationId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationNode {
    pub operation: AbstractOperation,
    pub provenance: Vec<PsiProvenance>,
    pub work: Vec<WorkSettlement>,
    pub effect: EffectLink,
    pub definitions: Vec<ValueDefinition>,
    pub uses: Vec<ValueUse>,
    pub successors: Vec<OptimizationEdge>,
    pub ownership: Vec<OwnershipEvent>,
}

macro_rules! structural_parameter_accessor {
    ($name:ty) => {
        impl $name {
            pub fn structural_parameter(
                &self,
                place: PlaceId,
            ) -> Option<&StructuralParameterDeclaration> {
                StructuralParameterDeclaration::find_by_place(&self.structural_parameters, place)
            }
        }
    };
}

impl OptimizationEdge {
    pub fn binding(&self, parameter: ValueId) -> Option<&ValueBinding> {
        self.bindings
            .iter()
            .find(|binding| binding.parameter == parameter)
    }

    pub fn structural_binding(
        &self,
        parameter: PlaceId,
    ) -> Option<&abstract_operations::AbstractStructuralBinding> {
        self.structural_bindings
            .iter()
            .find(|binding| binding.parameter == parameter)
    }
}

impl OptimizationNode {
    pub fn edge(&self, psi_edge: EdgeId) -> Option<&OptimizationEdge> {
        self.successors
            .iter()
            .find(|edge| edge.psi_edge == psi_edge)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationBlock {
    pub id: BlockId,
    pub structural_parameters: Vec<StructuralParameterDeclaration>,
    pub parameters: Vec<ValueDefinition>,
    pub nodes: Vec<OptimizationNode>,
}

structural_parameter_accessor!(OptimizationBlock);

impl OptimizationBlock {
    pub fn definitions(&self) -> impl Iterator<Item = &ValueDefinition> + '_ {
        self.nodes.iter().flat_map(|node| &node.definitions)
    }

    pub fn uses(&self) -> impl Iterator<Item = &ValueUse> + '_ {
        self.nodes.iter().flat_map(|node| &node.uses)
    }

    pub fn successors(&self) -> impl Iterator<Item = &OptimizationEdge> + '_ {
        self.nodes.iter().flat_map(|node| &node.successors)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PsiOptimizationFunction {
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>,
    pub entry: BlockId,
    pub parameters: Vec<ValueDefinition>,
    pub structural_parameters: Vec<StructuralParameterDeclaration>,
    pub structural_places: Vec<StructuralPlaceDeclaration>,
    pub result: AbstractFunctionResult,
    pub declared_places: Vec<PlaceId>,
    pub entry_claim_declarations: Vec<EntryClaim>,
    pub block_entry_claims: Vec<EntryClaim>,
    pub content_entry_claims: Vec<ContentEntryClaim>,
    pub verified_contract: Option<MachineContract>,
    pub evidence_contract_lanes: Vec<EvidenceContractLane>,
    pub entry_claims: Vec<ClaimId>,
    pub published_service_ceiling: Vec<ServiceId>,
    pub declared_service_reach: Vec<ServiceId>,
    pub facts: Vec<OptimizationFact>,
    pub blocks: Vec<OptimizationBlock>,
}

structural_parameter_accessor!(PsiOptimizationFunction);

impl PsiOptimizationFunction {
    pub fn block(&self, block: BlockId) -> Option<&OptimizationBlock> {
        self.block_index(block).map(|index| &self.blocks[index])
    }

    pub fn block_mut(&mut self, block: BlockId) -> Option<&mut OptimizationBlock> {
        self.block_index(block).map(|index| &mut self.blocks[index])
    }

    // Probe `id - 1` first for the common dense 1-based place numbering before
    // falling back to a linear scan (unlike `blocks`, `structural_places` is not
    // required to be sorted by `PlaceId`).
    pub fn structural_place(&self, place: PlaceId) -> Option<&StructuralPlaceDeclaration> {
        if let Some(index) = (place.get() as usize).checked_sub(1)
            && let Some(row) = self.structural_places.get(index)
            && row.id == place
        {
            return Some(row);
        }
        self.structural_places.iter().find(|row| row.id == place)
    }

    // Probe `id - 1` first for dense 1-based block IDs; `blocks` is guaranteed
    // strictly sorted by `BlockId`, so sparse IDs fall back to binary search.
    pub fn block_index(&self, id: BlockId) -> Option<usize> {
        if let Some(index) = (id.get() as usize).checked_sub(1)
            && self.blocks.get(index).is_some_and(|row| row.id == id)
        {
            return Some(index);
        }
        self.blocks.binary_search_by_key(&id, |row| row.id).ok()
    }

    pub fn block_nodes(&self) -> impl Iterator<Item = &OptimizationNode> + '_ {
        self.blocks.iter().flat_map(|block| &block.nodes)
    }

    pub fn block_edges(&self) -> impl Iterator<Item = &OptimizationEdge> + '_ {
        self.block_nodes().flat_map(|node| &node.successors)
    }

    pub fn block_parameters(&self) -> impl Iterator<Item = &ValueDefinition> + '_ {
        self.blocks.iter().flat_map(|block| &block.parameters)
    }

    pub fn operations(&self) -> impl Iterator<Item = &AbstractOperation> + '_ {
        self.block_nodes().map(|node| &node.operation)
    }

    pub fn block_structural_parameters(
        &self,
    ) -> impl Iterator<Item = &StructuralParameterDeclaration> + '_ {
        self.blocks
            .iter()
            .flat_map(|block| &block.structural_parameters)
    }

    pub fn block_structural_parameter(
        &self,
        place: PlaceId,
    ) -> Option<&StructuralParameterDeclaration> {
        self.block_structural_parameters()
            .find(|parameter| parameter.place == place)
    }

    // Returns the unique function or non-entry block structural parameter
    // backing `place`, failing closed on duplicate declarations or mismatched
    // parameter positions.
    pub fn arrival_parameter(&self, place: PlaceId) -> Option<&StructuralParameterDeclaration> {
        let mut declarations = self.structural_places.iter().filter(|row| row.id == place);
        let declaration = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        let mut parameters = self
            .structural_parameters
            .iter()
            .chain(self.block_structural_parameters())
            .filter(|parameter| parameter.place == place);
        let parameter = parameters.next()?;
        if parameters.next().is_some() {
            return None;
        }
        match declaration.kind {
            StructuralPlaceKind::Parameter { position }
                if position == parameter.position
                    && self
                        .structural_parameters
                        .iter()
                        .any(|row| row.place == place) => {}
            StructuralPlaceKind::BlockParameter { block, position }
                if block != self.entry
                    && position == parameter.position
                    && self
                        .block(block)
                        .and_then(|block| block.structural_parameters.get(position as usize))
                        .is_some_and(|row| row.place == place) => {}
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::Result => return None,
        }
        Some(parameter)
    }
}
