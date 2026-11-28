//! The scalar value yielded by a read can name its storage cell until an
//! overlapping write or a change in its captured selector.
use super::{Construct, DescriptorAnalysis, Lineage, ObservedRead, Storage, index};
use terminal_check_tables::Checked;
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment,
};

impl<'a> Storage<'a> {
    pub(super) fn record_reads(&mut self, references: &mut DescriptorAnalysis<'a>) -> Checked<()> {
        for block in &self.lowered.blocks {
            for (before, operation) in block.operations.iter().enumerate() {
                let (leaf, indexed_view) = if let Some(leaf) = self.read_leaf(operation)? {
                    (leaf, false)
                } else if let Some(leaf) = self.view_read_leaf(operation)? {
                    (leaf, true)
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
                if indexed_view && leaf.single_place().is_none() {
                    continue;
                }
                let value = operation
                    .result
                    .scalar_ref()
                    .ok_or_else(|| {
                        self.foreign(concerns, "a storage observation has no scalar result")
                    })?
                    .id;
                self.observations[index(block.id.get())]
                    .reads
                    .entry(leaf.place)
                    .or_default()
                    .push(ObservedRead {
                        operation: operation.id,
                        position: before + 1,
                        value,
                    });
            }
        }
        Ok(())
    }

    /// A view operation stores the descriptor path, selector and element path
    /// separately. Reconstruct the same cell a contract selects at the call.
    pub(super) fn view_read_leaf(&self, operation: &Operation) -> Checked<Option<Lineage>> {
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
        source.path.push(StructuralPathSegment::RuntimeIndex {
            index,
            obligation: bound,
        });
        source.path.extend_from_slice(element_path);
        self.argument(&source, concerns).map(Some)
    }
}
