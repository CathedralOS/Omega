// Dense per-place layout/register-class/escape facts and inlined provenance
// origin maps shared across AbstractOperations, TargetOperations,
// LegalizedOperations, and Stage 01 instruction selection.

use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, OperationId, PlaceId, ScalarType, StructuralTypeId,
    ValueId,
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

/// A caller-local scalar value created by inlining, mapped back to the value it
/// renames in its origin machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InlinedValueOrigin {
    pub value: ValueId,
    pub origin_machine: MachineId,
    pub origin_value: ValueId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InlinedObligationOrigin {
    pub operation: OperationId,
    pub obligation: ObligationId,
    pub origin_machine: MachineId,
    pub origin_operation: OperationId,
    pub origin_obligation: ObligationId,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct InlinedProvenanceOriginsData {
    operations: Vec<InlinedOperationOrigin>,
    edges: Vec<InlinedEdgeOrigin>,
    blocks: Vec<InlinedBlockOrigin>,
    obligations: Vec<InlinedObligationOrigin>,
    values: Option<std::sync::Arc<[InlinedValueOrigin]>>,
}

impl InlinedProvenanceOriginsData {
    fn is_empty(&self) -> bool {
        self.operations.is_empty()
            && self.edges.is_empty()
            && self.blocks.is_empty()
            && self.obligations.is_empty()
            && self
                .values
                .as_deref()
                .is_none_or(<[InlinedValueOrigin]>::is_empty)
    }
}

/// Sorted origin tables mapping caller-local IDs created by target-neutral
/// acyclic call inlining back to their source `(MachineId, origin_id)` so
/// `AcceptedObligationFact` lookup and provenance verification remain exact
/// without mutating sealed Terminal Psi obligation tables.
#[derive(Debug, Clone, Default, Eq)]
pub struct InlinedProvenanceOrigins {
    data: Option<std::sync::Arc<InlinedProvenanceOriginsData>>,
}

impl PartialEq for InlinedProvenanceOrigins {
    fn eq(&self, other: &Self) -> bool {
        match (&self.data, &other.data) {
            (None, None) => true,
            (Some(left), Some(right)) => std::sync::Arc::ptr_eq(left, right) || left == right,
            (Some(data), None) | (None, Some(data)) => data.is_empty(),
        }
    }
}

impl InlinedProvenanceOrigins {
    pub fn from_parts(
        operations: Vec<InlinedOperationOrigin>,
        edges: Vec<InlinedEdgeOrigin>,
        blocks: Vec<InlinedBlockOrigin>,
        obligations: Vec<InlinedObligationOrigin>,
    ) -> Self {
        let data = InlinedProvenanceOriginsData {
            operations,
            edges,
            blocks,
            obligations,
            values: None,
        };
        if data.is_empty() {
            Self::default()
        } else {
            Self {
                data: Some(std::sync::Arc::new(data)),
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.data.as_ref().is_none_or(|data| data.is_empty())
    }

    pub fn operations(&self) -> &[InlinedOperationOrigin] {
        self.data
            .as_deref()
            .map_or(&[], |data| data.operations.as_slice())
    }

    pub fn edges(&self) -> &[InlinedEdgeOrigin] {
        self.data
            .as_deref()
            .map_or(&[], |data| data.edges.as_slice())
    }

    pub fn blocks(&self) -> &[InlinedBlockOrigin] {
        self.data
            .as_deref()
            .map_or(&[], |data| data.blocks.as_slice())
    }

    pub fn obligations(&self) -> &[InlinedObligationOrigin] {
        self.data
            .as_deref()
            .map_or(&[], |data| data.obligations.as_slice())
    }

    pub fn values(&self) -> &[InlinedValueOrigin] {
        self.data
            .as_deref()
            .and_then(|data| data.values.as_deref())
            .unwrap_or(&[])
    }

    pub fn push_value(&mut self, row: InlinedValueOrigin) {
        let data = self.data_mut();
        let existing = data.values.as_deref().unwrap_or(&[]);
        let mut next = Vec::with_capacity(existing.len() + 1);
        next.extend_from_slice(existing);
        next.push(row);
        data.values = Some(std::sync::Arc::from(next));
    }

    pub fn extend_values(&mut self, rows: impl IntoIterator<Item = InlinedValueOrigin>) {
        let mut iter = rows.into_iter().peekable();
        if iter.peek().is_none() {
            return;
        }
        let data = self.data_mut();
        let existing = data.values.as_deref().unwrap_or(&[]);
        let mut next = Vec::with_capacity(existing.len());
        next.extend_from_slice(existing);
        next.extend(iter);
        data.values = Some(std::sync::Arc::from(next));
    }

    /// Maps a caller-local value created by inlining back to its origin machine.
    /// Values that inlining never created belong to `owner_machine` unchanged.
    pub fn resolve_value(&self, owner_machine: MachineId, value: ValueId) -> (MachineId, ValueId) {
        let values = self.values();
        if values.is_empty() {
            return (owner_machine, value);
        }
        let found = if values.is_sorted_by_key(|row| row.value) {
            values
                .binary_search_by_key(&value, |row| row.value)
                .ok()
                .map(|index| values[index])
        } else {
            values.iter().find(|row| row.value == value).copied()
        };
        found.map_or((owner_machine, value), |row| {
            (row.origin_machine, row.origin_value)
        })
    }

    fn data_mut(&mut self) -> &mut InlinedProvenanceOriginsData {
        std::sync::Arc::make_mut(
            self.data.get_or_insert_with(|| {
                std::sync::Arc::new(InlinedProvenanceOriginsData::default())
            }),
        )
    }

    pub fn push_operation(&mut self, row: InlinedOperationOrigin) {
        self.data_mut().operations.push(row);
    }

    pub fn push_edge(&mut self, row: InlinedEdgeOrigin) {
        self.data_mut().edges.push(row);
    }

    pub fn push_block(&mut self, row: InlinedBlockOrigin) {
        self.data_mut().blocks.push(row);
    }

    pub fn push_obligation(&mut self, row: InlinedObligationOrigin) {
        self.data_mut().obligations.push(row);
    }

    pub fn extend_obligations(&mut self, rows: impl IntoIterator<Item = InlinedObligationOrigin>) {
        let mut iter = rows.into_iter().peekable();
        if iter.peek().is_none() {
            return;
        }
        self.data_mut().obligations.extend(iter);
    }

    pub fn sort_and_dedup(&mut self) {
        let Some(data) = self.data.as_deref() else {
            return;
        };
        let sort_operations =
            data.operations.len() > 1 && !data.operations.is_sorted_by_key(|row| row.operation);
        let sort_edges = data.edges.len() > 1 && !data.edges.is_sorted_by_key(|row| row.edge);
        let sort_blocks = data.blocks.len() > 1 && !data.blocks.is_sorted_by_key(|row| row.block);
        let sort_obligations = data.obligations.len() > 1
            && !data
                .obligations
                .is_sorted_by_key(|row| (row.operation, row.obligation));
        let sort_values = data
            .values
            .as_deref()
            .is_some_and(|rows| rows.len() > 1 && !rows.is_sorted_by_key(|row| row.value));
        if !(sort_operations || sort_edges || sort_blocks || sort_obligations || sort_values) {
            return;
        }
        let data = self.data_mut();
        if sort_operations {
            data.operations.sort_unstable_by_key(|row| row.operation);
        }
        if sort_edges {
            data.edges.sort_unstable_by_key(|row| row.edge);
        }
        if sort_blocks {
            data.blocks.sort_unstable_by_key(|row| row.block);
        }
        if sort_obligations {
            data.obligations
                .sort_unstable_by_key(|row| (row.operation, row.obligation));
        }
        if sort_values && let Some(existing) = data.values.as_deref() {
            let mut sorted = existing.to_vec();
            sorted.sort_unstable_by_key(|row| row.value);
            data.values = Some(std::sync::Arc::from(sorted));
        }
    }

    pub fn resolve_obligation(
        &self,
        owner_machine: MachineId,
        operation: OperationId,
        obligation: ObligationId,
    ) -> (MachineId, OperationId, ObligationId) {
        let obligations = self.obligations();
        if !obligations.is_empty()
            && let Ok(index) = obligations.binary_search_by_key(&(operation, obligation), |row| {
                (row.operation, row.obligation)
            })
        {
            let row = obligations[index];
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
            .obligations()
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
            .operations()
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
        let operations = self.operations();
        if operations.is_empty() {
            return (owner_machine, operation);
        }
        match operations.binary_search_by_key(&operation, |row| row.operation) {
            Ok(index) => {
                let row = operations[index];
                (row.origin_machine, row.origin_operation)
            }
            Err(_) => (owner_machine, operation),
        }
    }

    pub fn resolve_edge(&self, owner_machine: MachineId, edge: EdgeId) -> (MachineId, EdgeId) {
        let edges = self.edges();
        if edges.is_empty() {
            return (owner_machine, edge);
        }
        match edges.binary_search_by_key(&edge, |row| row.edge) {
            Ok(index) => {
                let row = edges[index];
                (row.origin_machine, row.origin_edge)
            }
            Err(_) => (owner_machine, edge),
        }
    }

    pub fn resolve_block(&self, owner_machine: MachineId, block: BlockId) -> (MachineId, BlockId) {
        let blocks = self.blocks();
        if blocks.is_empty() {
            return (owner_machine, block);
        }
        match blocks.binary_search_by_key(&block, |row| row.block) {
            Ok(index) => {
                let row = blocks[index];
                (row.origin_machine, row.origin_block)
            }
            Err(_) => (owner_machine, block),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inlined_provenance_origins_is_pointer_sized_and_copy_on_write() {
        assert_eq!(
            std::mem::size_of::<InlinedProvenanceOrigins>(),
            std::mem::size_of::<Option<std::sync::Arc<()>>>()
        );
        let empty = InlinedProvenanceOrigins::default();
        assert!(empty.is_empty());
        assert_eq!(
            empty,
            InlinedProvenanceOrigins::from_parts(Vec::new(), Vec::new(), Vec::new(), Vec::new())
        );

        let mut shared = InlinedProvenanceOrigins::default();
        shared.push_operation(InlinedOperationOrigin {
            operation: OperationId::new(10).unwrap(),
            origin_machine: MachineId::new(2).unwrap(),
            origin_operation: OperationId::new(1).unwrap(),
        });
        shared.sort_and_dedup();

        let mut detached = shared.clone();
        assert_eq!(shared, detached);
        assert!(std::sync::Arc::ptr_eq(
            shared.data.as_ref().unwrap(),
            detached.data.as_ref().unwrap()
        ));

        // Sorting an already-sorted shared table must not detach it.
        detached.sort_and_dedup();
        assert!(std::sync::Arc::ptr_eq(
            shared.data.as_ref().unwrap(),
            detached.data.as_ref().unwrap()
        ));

        // Mutating detaches cleanly without affecting the original handle.
        detached.push_edge(InlinedEdgeOrigin {
            edge: EdgeId::new(20).unwrap(),
            origin_machine: MachineId::new(2).unwrap(),
            origin_edge: EdgeId::new(3).unwrap(),
        });
        assert_ne!(shared, detached);
        assert!(shared.edges().is_empty());
        assert_eq!(detached.edges().len(), 1);
    }
}
