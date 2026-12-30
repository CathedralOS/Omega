// Defines the CFG, SSA value, effect-link, work-settlement, and ownership-event carriers that form a `PsiOptimizationFunction`.

use super::MachineId;
use super::{
    AbstractFunctionResult, AbstractOperation, BlockId, ClaimId, EdgeId, EntryClaim, IntegerValue,
    ObligationId, OperationId, PlaceId, ServiceId, StructuralParameterDeclaration,
    StructuralPlaceDeclaration, StructuralTypeId, TerminalAffineCleanupAction, ValueBinding,
    ValueId,
};
pub use operation_evidence::provenance::{
    EffectLink, OwnershipEvent, PsiProvenance, ValueDefinition, ValueDefinitionSite, WorkSettlement,
};
use semantic_vocabulary::StructuralPlaceKind;

/// Zero-allocation inline sequence for the dominant 0-or-1-element node/edge metadata case.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum InlineList<T> {
    #[default]
    Empty,
    One(T),
    Many(Box<[T]>),
}

impl<T> InlineList<T> {
    pub const fn new() -> Self {
        Self::Empty
    }

    pub fn as_slice(&self) -> &[T] {
        match self {
            Self::Empty => &[],
            Self::One(item) => std::slice::from_ref(item),
            Self::Many(items) => items,
        }
    }

    pub fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Many(items) => items.len(),
        }
    }

    pub fn first(&self) -> Option<&T> {
        match self {
            Self::Empty => None,
            Self::One(item) => Some(item),
            Self::Many(items) => items.first(),
        }
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn push(&mut self, value: T) {
        let previous = std::mem::replace(self, Self::Empty);
        *self = match previous {
            Self::Empty => Self::One(value),
            Self::One(first) => Self::Many(Box::new([first, value])),
            Self::Many(items) => {
                let mut grown = Vec::with_capacity(items.len() + 1);
                grown.extend(items);
                grown.push(value);
                Self::Many(grown.into_boxed_slice())
            }
        };
    }

    pub fn map_ref<U>(&self, mut map: impl FnMut(&T) -> U) -> InlineList<U> {
        match self {
            Self::Empty => InlineList::Empty,
            Self::One(item) => InlineList::One(map(item)),
            Self::Many(items) => InlineList::Many(items.iter().map(map).collect()),
        }
    }

    pub fn from_vec(mut items: Vec<T>) -> Self {
        match items.len() {
            0 => Self::Empty,
            1 => Self::One(items.pop().expect("single item")),
            _ => Self::Many(items.into_boxed_slice()),
        }
    }

    pub fn from_slice_cloned(items: &[T]) -> Self
    where
        T: Clone,
    {
        match items {
            [] => Self::Empty,
            [single] => Self::One(single.clone()),
            many => Self::Many(many.into()),
        }
    }

    pub fn from_option(item: Option<T>) -> Self {
        match item {
            None => Self::Empty,
            Some(value) => Self::One(value),
        }
    }
}

impl<T> std::ops::Deref for InlineList<T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<T> AsRef<[T]> for InlineList<T> {
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> From<Vec<T>> for InlineList<T> {
    fn from(items: Vec<T>) -> Self {
        Self::from_vec(items)
    }
}

impl<T> FromIterator<T> for InlineList<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            return Self::Empty;
        };
        let Some(second) = iter.next() else {
            return Self::One(first);
        };
        let mut items = Vec::with_capacity(2 + iter.size_hint().0);
        items.push(first);
        items.push(second);
        items.extend(iter);
        Self::Many(items.into_boxed_slice())
    }
}

impl<'a, T> IntoIterator for &'a InlineList<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<T: PartialEq> PartialEq<Vec<T>> for InlineList<T> {
    fn eq(&self, other: &Vec<T>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<InlineList<T>> for Vec<T> {
    fn eq(&self, other: &InlineList<T>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq> PartialEq<[T]> for InlineList<T> {
    fn eq(&self, other: &[T]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq> PartialEq<&[T]> for InlineList<T> {
    fn eq(&self, other: &&[T]) -> bool {
        self.as_slice() == *other
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueUse {
    pub value: ValueId,
    pub block: BlockId,
    pub node: u32, // Zero-based index within `block.operations()`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationEdge {
    pub psi_edge: EdgeId,
    pub target: BlockId,
    pub bindings: Vec<ValueBinding>,
    pub structural_bindings: Vec<abstract_operations::AbstractStructuralBinding>,
    pub cleanup_actions: Vec<TerminalAffineCleanupAction>,
    pub provenance: InlineList<PsiProvenance>,
    pub work: InlineList<WorkSettlement>,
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

/// Borrowed view of one operation and the evidence at its block ordinal.
/// Keeping the two columns separate lets the inliner take a complete operation
/// buffer without moving its payloads or manufacturing placeholder operations.
#[derive(Debug, Clone, Copy)]
pub struct OptimizationNode<'block> {
    pub operation: &'block AbstractOperation,
    pub metadata: &'block OptimizationNodeMetadata,
}

impl std::ops::Deref for OptimizationNode<'_> {
    type Target = OptimizationNodeMetadata;

    fn deref(&self) -> &Self::Target {
        self.metadata
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationNodeMetadata {
    pub provenance: InlineList<PsiProvenance>,
    pub work: InlineList<WorkSettlement>,
    pub effect: EffectLink,
    pub definitions: InlineList<ValueDefinition>,
    pub uses: InlineList<ValueUse>,
    pub successors: Box<[OptimizationEdge]>,
    pub ownership: InlineList<OwnershipEvent>,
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

impl OptimizationNodeMetadata {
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
    pub(crate) operations: Vec<AbstractOperation>,
    pub metadata: Box<[OptimizationNodeMetadata]>,
}

structural_parameter_accessor!(OptimizationBlock);

impl OptimizationBlock {
    pub fn new(
        id: BlockId,
        structural_parameters: Vec<StructuralParameterDeclaration>,
        parameters: Vec<ValueDefinition>,
        operations: Vec<AbstractOperation>,
        metadata: Box<[OptimizationNodeMetadata]>,
    ) -> Self {
        assert_eq!(
            operations.len(),
            metadata.len(),
            "operation metadata roster"
        );
        Self {
            id,
            structural_parameters,
            parameters,
            operations,
            metadata,
        }
    }

    pub fn operations(&self) -> &[AbstractOperation] {
        &self.operations
    }

    pub fn nodes(
        &self,
    ) -> impl DoubleEndedIterator<Item = OptimizationNode<'_>> + ExactSizeIterator {
        assert_eq!(
            self.operations.len(),
            self.metadata.len(),
            "operation metadata roster"
        );
        self.operations
            .iter()
            .zip(&self.metadata)
            .map(|(operation, metadata)| OptimizationNode {
                operation,
                metadata,
            })
    }

    pub fn node(&self, position: usize) -> Option<OptimizationNode<'_>> {
        Some(OptimizationNode {
            operation: self.operations.get(position)?,
            metadata: self.metadata.get(position)?,
        })
    }

    pub fn definitions(&self) -> impl Iterator<Item = &ValueDefinition> + '_ {
        self.metadata
            .iter()
            .flat_map(|node| node.definitions.iter())
    }

    pub fn uses(&self) -> impl Iterator<Item = &ValueUse> + '_ {
        self.metadata.iter().flat_map(|node| node.uses.iter())
    }

    pub fn successors(&self) -> impl Iterator<Item = &OptimizationEdge> + '_ {
        self.metadata.iter().flat_map(|node| node.successors.iter())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PsiOptimizationFunction {
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>,
    pub entry: BlockId,
    pub parameters: Vec<ValueDefinition>,
    pub structural_parameters: std::sync::Arc<[StructuralParameterDeclaration]>,
    pub structural_places: std::sync::Arc<[StructuralPlaceDeclaration]>,
    pub result: AbstractFunctionResult,
    pub declared_places: Vec<PlaceId>,
    pub entry_claim_declarations: std::sync::Arc<[EntryClaim]>,
    pub block_entry_claims: std::sync::Arc<[EntryClaim]>,
    pub(crate) contract_custody_digest: Option<[u8; 32]>, // 256-bit custody digest of `source.contract` + machine `evidence_contract_lanes`; verified by `validate_runtime_evidence_context`.
    pub entry_claims: Vec<ClaimId>,
    pub published_service_ceiling: std::sync::Arc<[ServiceId]>,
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

    // Probe `id - 1` first for the common dense 1-based place numbering;
    // sparse tables are canonically sorted by `PlaceId`.
    pub fn structural_place(&self, place: PlaceId) -> Option<&StructuralPlaceDeclaration> {
        if let Some(index) = (place.get() as usize).checked_sub(1)
            && let Some(row) = self.structural_places.get(index)
            && row.id == place
        {
            return Some(row);
        }
        self.structural_places
            .binary_search_by_key(&place, |row| row.id)
            .ok()
            .map(|index| &self.structural_places[index])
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

    pub fn operation_count(&self) -> usize {
        self.blocks.iter().map(|block| block.operations.len()).sum()
    }

    pub fn block_nodes(&self) -> impl Iterator<Item = OptimizationNode<'_>> + '_ {
        self.blocks.iter().flat_map(OptimizationBlock::nodes)
    }

    pub fn block_edges(&self) -> impl Iterator<Item = &OptimizationEdge> + '_ {
        self.blocks.iter().flat_map(OptimizationBlock::successors)
    }

    pub fn block_parameters(&self) -> impl Iterator<Item = &ValueDefinition> + '_ {
        self.blocks.iter().flat_map(|block| &block.parameters)
    }

    pub fn operations(&self) -> impl Iterator<Item = &AbstractOperation> + '_ {
        self.blocks.iter().flat_map(OptimizationBlock::operations)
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
        let declaration = self.structural_place(place)?;
        match declaration.kind {
            StructuralPlaceKind::Parameter { position } => {
                let parameter = self.structural_parameters.get(position as usize)?;
                (parameter.place == place && parameter.position == position).then_some(parameter)
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if block == self.entry {
                    return None;
                }
                let parameter = self
                    .block(block)?
                    .structural_parameters
                    .get(position as usize)?;
                (parameter.place == place && parameter.position == position).then_some(parameter)
            }
            StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::Result => None,
        }
    }
}
