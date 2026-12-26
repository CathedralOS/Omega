// Dense per-place layout/register-class/escape facts and inlined provenance
// origin maps shared across AbstractOperations, TargetOperations,
// LegalizedOperations, and Stage 01 instruction selection.

use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, OperationId, PlaceId, ScalarType, StructuralTypeId,
};

/// Register-class classification for a structural place derived directly from
/// its declared Terminal Psi type layout.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlaceRegisterClass {
    Scalar(ScalarType),
    Vector128,
    Vector256,
    Vector512,
    Aggregate,
}

impl PlaceRegisterClass {
    pub const fn is_vector(self) -> bool {
        matches!(self, Self::Vector128 | Self::Vector256 | Self::Vector512)
    }

    pub const fn is_float(self) -> bool {
        matches!(self, Self::Scalar(ScalarType::IeeeFloat(_)))
    }
}

/// Dense per-place semantic fact computed once from Terminal Psi and preserved
/// across target-neutral transforms so downstream instruction selection never
/// re-infers type shape or escape state heuristically.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceFact {
    pub place: PlaceId,
    pub structural_type: StructuralTypeId,
    pub byte_size: u32,
    pub alignment: u16,
    pub reg_class: PlaceRegisterClass,
    pub escapes_address: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InlinedOperationOrigin {
    pub operation: OperationId,
    pub origin_machine: MachineId,
    pub origin_operation: OperationId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InlinedEdgeOrigin {
    pub edge: EdgeId,
    pub origin_machine: MachineId,
    pub origin_edge: EdgeId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InlinedBlockOrigin {
    pub block: BlockId,
    pub origin_machine: MachineId,
    pub origin_block: BlockId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InlinedObligationOrigin {
    pub operation: OperationId,
    pub obligation: ObligationId,
    pub origin_machine: MachineId,
    pub origin_operation: OperationId,
    pub origin_obligation: ObligationId,
}

/// Sorted origin tables mapping caller-local IDs created by target-neutral
/// acyclic call inlining back to their source `(MachineId, origin_id)` so
/// `AcceptedObligationFact` lookup and provenance verification remain exact
/// without mutating sealed Terminal Psi obligation tables.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InlinedProvenanceOrigins {
    pub operations: Vec<InlinedOperationOrigin>,
    pub edges: Vec<InlinedEdgeOrigin>,
    pub blocks: Vec<InlinedBlockOrigin>,
    pub obligations: std::sync::Arc<[InlinedObligationOrigin]>,
}

impl InlinedProvenanceOrigins {
    pub fn is_empty(&self) -> bool {
        self.operations.is_empty()
            && self.edges.is_empty()
            && self.blocks.is_empty()
            && self.obligations.is_empty()
    }

    pub fn extend_obligations(&mut self, rows: impl IntoIterator<Item = InlinedObligationOrigin>) {
        let mut iter = rows.into_iter().peekable();
        if iter.peek().is_none() {
            return;
        }
        let mut combined = Vec::with_capacity(self.obligations.len() + iter.size_hint().0);
        combined.extend_from_slice(&self.obligations);
        combined.extend(iter);
        self.obligations = combined.into();
    }

    pub fn sort_and_dedup(&mut self) {
        if self.operations.len() > 1 && !self.operations.is_sorted_by_key(|row| row.operation) {
            self.operations.sort_unstable_by_key(|row| row.operation);
        }
        if self.edges.len() > 1 && !self.edges.is_sorted_by_key(|row| row.edge) {
            self.edges.sort_unstable_by_key(|row| row.edge);
        }
        if self.blocks.len() > 1 && !self.blocks.is_sorted_by_key(|row| row.block) {
            self.blocks.sort_unstable_by_key(|row| row.block);
        }
        if self.obligations.len() > 1
            && !self
                .obligations
                .is_sorted_by_key(|row| (row.operation, row.obligation))
        {
            let mut sorted = self.obligations.to_vec();
            sorted.sort_unstable_by_key(|row| (row.operation, row.obligation));
            self.obligations = sorted.into();
        }
    }

    pub fn resolve_obligation(
        &self,
        owner_machine: MachineId,
        operation: OperationId,
        obligation: ObligationId,
    ) -> (MachineId, OperationId, ObligationId) {
        if !self.obligations.is_empty()
            && let Ok(index) = self
                .obligations
                .binary_search_by_key(&(operation, obligation), |row| {
                    (row.operation, row.obligation)
                })
        {
            let row = self.obligations[index];
            return (
                row.origin_machine,
                row.origin_operation,
                row.origin_obligation,
            );
        }
        let (origin_machine, origin_operation) = self.resolve_operation(owner_machine, operation);
        (origin_machine, origin_operation, obligation)
    }

    pub fn resolve_obligation_unsorted(
        &self,
        owner_machine: MachineId,
        operation: OperationId,
        obligation: ObligationId,
    ) -> (MachineId, OperationId, ObligationId) {
        if let Some(row) = self
            .obligations
            .iter()
            .find(|row| row.operation == operation && row.obligation == obligation)
        {
            return (
                row.origin_machine,
                row.origin_operation,
                row.origin_obligation,
            );
        }
        if let Some(row) = self
            .operations
            .iter()
            .find(|row| row.operation == operation)
        {
            return (row.origin_machine, row.origin_operation, obligation);
        }
        (owner_machine, operation, obligation)
    }

    pub fn resolve_operation(
        &self,
        owner_machine: MachineId,
        operation: OperationId,
    ) -> (MachineId, OperationId) {
        if self.operations.is_empty() {
            return (owner_machine, operation);
        }
        match self
            .operations
            .binary_search_by_key(&operation, |row| row.operation)
        {
            Ok(index) => {
                let row = self.operations[index];
                (row.origin_machine, row.origin_operation)
            }
            Err(_) => (owner_machine, operation),
        }
    }

    pub fn resolve_edge(&self, owner_machine: MachineId, edge: EdgeId) -> (MachineId, EdgeId) {
        if self.edges.is_empty() {
            return (owner_machine, edge);
        }
        match self.edges.binary_search_by_key(&edge, |row| row.edge) {
            Ok(index) => {
                let row = self.edges[index];
                (row.origin_machine, row.origin_edge)
            }
            Err(_) => (owner_machine, edge),
        }
    }

    pub fn resolve_block(&self, owner_machine: MachineId, block: BlockId) -> (MachineId, BlockId) {
        if self.blocks.is_empty() {
            return (owner_machine, block);
        }
        match self.blocks.binary_search_by_key(&block, |row| row.block) {
            Ok(index) => {
                let row = self.blocks[index];
                (row.origin_machine, row.origin_block)
            }
            Err(_) => (owner_machine, block),
        }
    }
}
