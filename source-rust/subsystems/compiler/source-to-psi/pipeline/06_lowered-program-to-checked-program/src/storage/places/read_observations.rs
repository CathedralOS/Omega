//! The scalar value yielded by a read can name its storage cell until an
//! overlapping write or a change in its captured selector.
use super::{
    Backing, BlockId, Construct, DescriptorAnalysis, Lineage, MachineTables, ObservedRead,
    ProgramPoint, Storage, index, overlap,
};
use terminal_check_tables::{Checked, RefusalReason};
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment,
};

impl<'a> Storage<'a> {
    pub(super) fn observations_of(
        &self,
        block: BlockId,
        tables: &MachineTables,
        leaf: &Lineage,
    ) -> Option<&[ObservedRead]> {
        let reads = &self.observations[index(block.get())].reads;
        if reads.is_empty() {
            return None;
        }
        reads
            .get(&self.observation_key(tables, leaf))
            .map(Vec::as_slice)
    }

    pub(super) fn record_reads(
        &mut self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<()> {
        for block in &self.lowered.blocks {
            for (before, operation) in block.operations.iter().enumerate() {
                let (leaf, descriptor) = if let Some(leaf) = self.read_leaf(operation)? {
                    (leaf, None)
                } else if let Some((descriptor, leaf)) = self.indexed_view_read(operation)? {
                    (leaf, Some(descriptor))
                } else {
                    continue;
                };
                let concerns = Construct::Operation(operation.id);
                // A read through a provider reference yields a fresh scalar.
                // Its public permission identifies no address for a later read to observe.
                if let Some(at) = self.descriptor_position((block.id, before))
                    && self
                        .provider_referent(references, &leaf, at, concerns)?
                        .is_some()
                {
                    continue;
                }
                let leaf = self.backing(references, &leaf, block.id, before, concerns)?;
                let mut payloads = Vec::new();
                if let Some(descriptor) = descriptor {
                    let Some(cell) = leaf.single_place() else {
                        continue;
                    };
                    let Some(at) = self.descriptor_position((block.id, before)) else {
                        continue;
                    };
                    let origins = match self.payload_backings(references, &descriptor, at, concerns)
                    {
                        Ok(origins) if origins.is_empty() => continue,
                        Ok(origins) => origins,
                        Err(refusal) if refusal.reason == RefusalReason::Unsupported => continue,
                        Err(refusal) => return Err(refusal),
                    };
                    for origin in origins {
                        let place = origin.place();
                        if cell.root != place.root || !cell.segments.starts_with(&place.segments) {
                            payloads.push(Backing::direct(place.clone()));
                        }
                    }
                }
                let value = operation
                    .result
                    .scalar_ref()
                    .ok_or_else(|| {
                        self.foreign(concerns, "a storage observation has no scalar result")
                    })?
                    .id;
                let key = self.observation_key(tables, &leaf.place);
                self.forming().observations[index(block.id.get())]
                    .reads
                    .entry(key)
                    .or_default()
                    .push(ObservedRead {
                        payloads,
                        operation: operation.id,
                        position: before + 1,
                        value,
                    });
            }
        }
        Ok(())
    }

    /// A subview has its own index origin, but its payload can change through
    /// another descriptor. Follow the ordinary write log between the dominating
    /// read and its use. Stop each path at the most recent execution of the read.
    pub(super) fn read_is_current(
        &self,
        read: &ObservedRead,
        read_block: BlockId,
        used: Option<ProgramPoint>,
        concerns: Construct,
    ) -> Checked<bool> {
        let used =
            used.ok_or_else(|| self.foreign(concerns, "a storage trace has no use point"))?;
        if !self
            .graph
            .dominates(ProgramPoint::AfterOperation(read.operation), used)?
        {
            return Ok(false);
        }
        if read.payloads.is_empty() {
            return Ok(true);
        }
        let mut pending = vec![self.graph.locate(used)?];
        let mut visited = vec![false; self.graph.block_count()];
        while let Some((block, end)) = pending.pop() {
            let reaches_read = block == read_block && end >= read.position;
            let start = if reaches_read { read.position } else { 0 };
            for payload in &read.payloads {
                if self
                    .reaching_writes_rev(block, end, payload)
                    .take_while(|(_, row)| row.position > start)
                    .any(|(_, row)| overlap(&row.backing, payload))
                {
                    return Ok(false);
                }
            }
            if !reaches_read {
                for &predecessor in self.graph.predecessors(block)? {
                    if !std::mem::replace(&mut visited[index(predecessor.get())], true) {
                        pending.push((predecessor, usize::MAX));
                    }
                }
            }
        }
        Ok(true)
    }

    /// A view operation stores the descriptor path, selector and element path
    /// separately. Reconstruct the same cell a contract selects at the call.
    pub(super) fn indexed_view_read(
        &self,
        operation: &Operation,
    ) -> Checked<Option<(Lineage, Lineage)>> {
        let concerns = Construct::Operation(operation.id);
        let (mut source, index, bound, element_path) = match &operation.kind {
            OperationKind::ByteSequenceRead {
                source,
                index,
                obligation,
                ..
            } => (
                StructuralArgument::whole(*source, StructuralAccess::SharedBorrow),
                *index,
                *obligation,
                &[][..],
            ),
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                index,
                obligation,
                ..
            } => (
                self.byte_field_argument(*source, path, *field, concerns)?,
                *index,
                *obligation,
                &[][..],
            ),
            OperationKind::ElementViewRead {
                source,
                index,
                obligation,
                path,
                ..
            } => (source.clone(), *index, *obligation, path.as_slice()),
            _ => return Ok(None),
        };
        let descriptor = self.argument(&source, concerns)?;
        source.path.push(StructuralPathSegment::RuntimeIndex {
            index,
            obligation: bound,
        });
        source.path.extend_from_slice(element_path);
        Ok(Some((descriptor, self.argument(&source, concerns)?)))
    }
}
