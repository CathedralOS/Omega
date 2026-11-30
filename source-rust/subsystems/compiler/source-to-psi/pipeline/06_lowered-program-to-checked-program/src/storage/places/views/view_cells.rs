//! Resolve a checked view selection to its inline array cell. The ordinary
//! storage query then reads the value reaching that cell at the use point.
use super::super::reads::read_selectors::{fixed_index, selector_literal};
use super::super::{
    BlockId, Checked, Construct, DescriptorAnalysis, Lineage, MachineTables, Operation,
    OperationKind, Segment, Storage, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeShape, ValueId,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

pub(in crate::storage::places) struct ViewAccess {
    pub(in crate::storage::places) descriptor: Lineage,
    pub(in crate::storage::places) selected: Lineage,
    pub(in crate::storage::places) stored_value: Option<ValueId>,
}

impl<'a> Storage<'a> {
    /// A view operation stores the descriptor path, selector and element path
    /// separately. Reconstruct the same cell a contract selects at the call.
    pub(in crate::storage::places) fn indexed_view_access(
        &self,
        operation: &Operation,
    ) -> Checked<Option<ViewAccess>> {
        let concerns = Construct::Operation(operation.id);
        let (mut source, index, bound, element_path, stored_value) = match &operation.kind {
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
                None,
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
                None,
            ),
            OperationKind::ElementViewRead {
                source,
                index,
                obligation,
                path,
                ..
            } => (source.clone(), *index, *obligation, path.as_slice(), None),
            OperationKind::ByteSequenceWrite {
                destination,
                index,
                value,
                obligation,
                ..
            } => (
                StructuralArgument::whole(*destination, StructuralAccess::MutableBorrow),
                *index,
                *obligation,
                &[][..],
                Some(*value),
            ),
            OperationKind::ElementViewWrite {
                destination,
                index,
                value,
                obligation,
                path,
                ..
            } => (
                destination.clone(),
                *index,
                *obligation,
                path.as_slice(),
                Some(*value),
            ),
            _ => return Ok(None),
        };
        let descriptor = self.argument(&source, concerns)?;
        source.path.push(StructuralPathSegment::RuntimeIndex {
            index,
            obligation: bound,
        });
        source.path.extend_from_slice(element_path);
        Ok(Some(ViewAccess {
            descriptor,
            selected: self.argument(&source, concerns)?,
            stored_value,
        }))
    }

    pub(in crate::storage::places) fn captured_array_cell(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        view: &Lineage,
        index: u64,
        point: (BlockId, usize),
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Machine;
        let Some(row) = self.projection_type(view, concerns) else {
            return Ok(None);
        };
        let view_type = &self.declaration(row, concerns)?.shape;
        if !view_type.is_view_descriptor() {
            return Ok(None);
        }
        let Some(location) = view.descriptor_location() else {
            return Ok(None);
        };
        let Some(at) = self.descriptor_position(point) else {
            return Ok(None);
        };
        let Some(origins) = references.symbolic_source_origins(self.machine, at, &location) else {
            return Ok(None);
        };
        let [
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, projection }),
        ] = origins.as_slice()
        else {
            return Ok(None);
        };
        let selected = projection.then(&Projection::new(&[StructuralPathSegment::FixedIndex(
            index,
        )]));
        let Some((cell, element)) = self.fixed_array_cell(*source, &selected, concerns)? else {
            return Ok(None);
        };
        let same_element = match view_type {
            StructuralTypeShape::ElementView {
                element: viewed, ..
            } => *viewed == element,
            _ => super::byte_views::is_plain_byte_element(self.declaration(element, concerns)?),
        };
        Ok(same_element.then_some(cell))
    }

    pub(in crate::storage::places) fn captured_access_cell(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        access: &ViewAccess,
        point: (BlockId, usize),
    ) -> Checked<Option<Lineage>> {
        let Some((Segment::RuntimeIndex { selector }, tail)) = access
            .selected
            .segments
            .get(access.descriptor.segments.len()..)
            .and_then(|path| path.split_first())
        else {
            return Ok(None);
        };
        let Some(index) = selector_literal(self, tables, *selector).and_then(fixed_index) else {
            return Ok(None);
        };
        Ok(self
            .captured_array_cell(references, &access.descriptor, index, point)?
            .map(|mut cell| {
                cell.segments.extend_from_slice(tail);
                cell
            }))
    }
}
