// Records per-block scalar reads into `StoragePlan::observations` and verifies
// whether a dominating read's backing payloads remain unwritten at a later use.

use super::super::{
    Backing, BlockId, Construct, DescriptorAnalysis, Lineage, MachineTables, ObservedRead,
    ProgramPoint, Storage, index,
};
use terminal_check_tables::{Checked, RefusalReason};

use super::super::views::view_cells::ViewAccess;
use terminal_psi::Operation;

pub(in crate::storage::places) enum ReadSource {
    Place(Lineage),
    View(ViewAccess),
}

impl<'a> Storage<'a> {
    /// A scalar read either names a place directly or selects through a
    /// descriptor whose backing can be recovered at the read.
    pub(in crate::storage::places) fn read_source(
        &self,
        operation: &Operation,
    ) -> Checked<Option<ReadSource>> {
        if let Some(place) = self.read_leaf(operation)? {
            return Ok(Some(ReadSource::Place(place)));
        }
        Ok(self
            .indexed_view_access(operation)?
            .filter(|access| access.stored_value.is_none() && !access.wide_byte_access)
            .map(ReadSource::View))
    }

    pub(in crate::storage::places) fn observations_of(
        &self,
        block: BlockId,
        tables: &MachineTables,
        leaf: &Lineage,
        key: &mut Option<super::read_selectors::ReadCell>,
    ) -> Option<&[ObservedRead]> {
        let observations = &self.observations[index(block.get())];
        if !observations.has_reads() {
            return None;
        }
        observations.reads_for(key.get_or_insert_with(|| self.observation_key(tables, leaf)))
    }

    pub(in crate::storage::places) fn record_reads(
        &mut self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<()> {
        let mut block_reads = Vec::new();
        for block in &self.lowered.blocks {
            block_reads.clear();
            for (before, operation) in block.operations.iter().enumerate() {
                let (leaf, descriptor) = match self.read_source(operation)? {
                    Some(ReadSource::Place(leaf)) => (leaf, None),
                    Some(ReadSource::View(access)) => {
                        let leaf = self
                            .captured_access_cell(references, tables, &access, (block.id, before))?
                            .unwrap_or(access.selected);
                        (leaf, Some(access.descriptor))
                    }
                    None => continue,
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
                    // A provider-returned view may alias external memory not
                    // represented in local payload backings, so treat reads
                    // through it as fresh values just like provider references.
                    if let Some(location) = descriptor.descriptor_location()
                        && references
                            .symbolic_source_origins(self.machine, at, &location)
                            .is_some_and(|origins| {
                                origins.iter().any(|origin| {
                                    matches!(
                                        origin,
                                        terminal_semantics::descriptor_results::DescriptorSourceOrigin::Provider(_)
                                    )
                                })
                            })
                    {
                        continue;
                    }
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
                block_reads.push((
                    key,
                    ObservedRead {
                        payloads,
                        operation: operation.id,
                        position: before + 1,
                        value,
                    },
                ));
            }
            if !block_reads.is_empty() {
                self.forming().observations[index(block.id.get())].set_reads(&mut block_reads);
            }
        }
        Ok(())
    }

    /// A subview has its own index origin, but its payload can change through
    /// another descriptor. Follow the ordinary write log between the dominating
    /// read and its use. Stop each path at the most recent execution of the read.
    pub(in crate::storage::places) fn read_is_current(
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
        self.payloads_unchanged_at(&read.payloads, Some((read_block, read.position)), used)
    }

    /// With no producing operation, the observation was made on machine entry.
    pub(in crate::storage::places) fn payloads_unchanged_at(
        &self,
        payloads: &[Backing],
        producer: Option<(BlockId, usize)>,
        used: ProgramPoint,
    ) -> Checked<bool> {
        if payloads.is_empty() {
            return Ok(true);
        }
        let mut pending = vec![self.graph.locate(used)?];
        let mut visited = crate::places::InlineBitset::new();
        while let Some((block, end)) = pending.pop() {
            let start = producer.and_then(|(origin, position)| {
                (block == origin && end >= position).then_some(position)
            });
            for payload in payloads {
                if self
                    .reaching_writes_rev(block, end, payload)
                    .take_while(|(_, row)| row.position > start.unwrap_or(0))
                    .any(|(_, row)| {
                        crate::places::overlap(&self.field_overlaps, &row.backing, payload)
                    })
                {
                    return Ok(false);
                }
            }
            if start.is_none() {
                for &predecessor in self.graph.predecessors(block)? {
                    if visited.insert(index(predecessor.get())) {
                        pending.push((predecessor, usize::MAX));
                    }
                }
            }
        }
        Ok(true)
    }
}
