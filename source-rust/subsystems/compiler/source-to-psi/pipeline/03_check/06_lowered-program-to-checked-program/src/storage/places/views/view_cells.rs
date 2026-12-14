//! Resolve a checked view selection to its inline array cell. The ordinary
//! storage query then reads the value reaching that cell at the use point.
use super::super::reads::read_selectors::{fixed_index, selector_literal};
use super::super::{
    BlockId, Checked, Construct, DescriptorAnalysis, Lineage, MachineTables, Operation,
    OperationKind, Segment, Storage, StructuralPathSegment, StructuralTypeShape, ValueId,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_results::{DescriptorCallOrigin, DescriptorSourceOrigin};

pub(in crate::storage::places) struct ViewAccess {
    pub(in crate::storage::places) descriptor: Lineage,
    pub(in crate::storage::places) selected: Lineage,
    pub(in crate::storage::places) stored_value: Option<ValueId>,
    pub(in crate::storage::places) wide_byte_access: bool,
}

impl<'a> Storage<'a> {
    /// A view operation stores the descriptor path, selector and element path
    /// separately. Reconstruct the same cell a contract selects at the call.
    pub(in crate::storage::places) fn indexed_view_access(
        &self,
        operation: &Operation,
    ) -> Checked<Option<ViewAccess>> {
        let concerns = Construct::Operation(operation.id);
        let field_source;
        let (source, index, obligation, element_path, stored_value) = match &operation.kind {
            OperationKind::ByteSequenceRead {
                source,
                index,
                obligation,
                ..
            } => (source, *index, *obligation, &[][..], None),
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                index,
                obligation,
                ..
            } => {
                field_source = self.byte_field_argument(*source, path, *field, concerns)?;
                (&field_source, *index, *obligation, &[][..], None)
            }
            OperationKind::ElementViewRead {
                source,
                index,
                obligation,
                path,
                ..
            } => (source, *index, *obligation, path.as_slice(), None),
            OperationKind::ByteSequenceWrite {
                destination,
                index,
                value,
                obligation,
                ..
            } => (destination, *index, *obligation, &[][..], Some(*value)),
            OperationKind::ElementViewWrite {
                destination,
                index,
                value,
                obligation,
                path,
                ..
            } => (
                destination,
                *index,
                *obligation,
                path.as_slice(),
                Some(*value),
            ),
            _ => return Ok(None),
        };
        let descriptor = self.argument(source, concerns)?;
        // A selector needs no further field resolution. A trailing fixed range
        // still needs the full path check for its required presentation.
        let selected = if element_path.is_empty()
            && !matches!(
                source.path.last(),
                Some(StructuralPathSegment::FixedRange { .. })
            ) {
            let cell = descriptor.beneath(&[Segment::RuntimeIndex { selector: index }]);
            self.shape(&cell, concerns)?;
            cell
        } else {
            let mut path = Vec::with_capacity(source.path.len() + 1 + element_path.len());
            path.extend_from_slice(&source.path);
            path.push(StructuralPathSegment::RuntimeIndex { index, obligation });
            path.extend_from_slice(element_path);
            self.stored_at(source.place, &path, concerns)?
        };
        let wide_byte_access = match &operation.kind {
            OperationKind::ByteSequenceRead { .. } => {
                operation.result.scalar_ref().is_some_and(|result| {
                    !matches!(
                        result.scalar_type,
                        semantic_vocabulary::ScalarType::Integer(integer)
                            if integer.bits() == Some(8)
                    )
                })
            }
            _ => false,
        };
        Ok(Some(ViewAccess {
            descriptor,
            selected,
            stored_value,
            wide_byte_access,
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

    /// Resolve a constant-index access directly through a single un-subsliced
    /// incoming view descriptor (no local wrapper, no subslice window, no alias
    /// join). Because every later overlapping mutation through any derived
    /// subslice, alias, or call logs on this same canonical incoming view, cell-
    /// level `FixedIndex` tracking stays sound.
    fn captured_incoming_view_cell(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        view: &Lineage,
        index: u64,
        point: (BlockId, usize),
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Machine;
        let is_view = match self.shape(view, concerns)? {
            super::super::Shape::View => true,
            super::super::Shape::Typed(row) => {
                self.declaration(row, concerns)?.shape.is_view_descriptor()
            }
            _ => false,
        };
        if !is_view {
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
        let [origin] = origins.as_slice() else {
            return Ok(None);
        };
        let unsubsliced_incoming = match origin {
            DescriptorSourceOrigin::IncomingSlot(_) => true,
            DescriptorSourceOrigin::IncomingContents { query, projection } => {
                *projection == Projection::new(&[]) && query.exact_location().is_some()
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) => {
                *projection == Projection::new(&[])
                    && self
                        .root_type(*source, concerns)
                        .ok()
                        .and_then(|ty| self.declaration(ty, concerns).ok())
                        .is_some_and(|declared| declared.shape.is_view_descriptor())
            }
            _ => false,
        };
        if !unsubsliced_incoming {
            return Ok(None);
        }
        let Ok(backings) = self.payload_backings(references, view, at, concerns) else {
            return Ok(None);
        };
        let [super::view_payloads::PayloadBacking::IncomingView(incoming)] = backings.as_slice()
        else {
            return Ok(None);
        };
        let descriptor_backing = self.backing(references, view, point.0, point.1, concerns)?;
        if descriptor_backing.single_place() != Some(incoming) {
            return Ok(None);
        }
        let mut cell = incoming.clone();
        cell.segments.push(Segment::FixedIndex(index));
        Ok(Some(cell))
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
        let cell = match self.captured_array_cell(references, &access.descriptor, index, point)? {
            Some(cell) => Some(cell),
            None => {
                self.captured_incoming_view_cell(references, &access.descriptor, index, point)?
            }
        };
        Ok(cell.map(|mut cell| {
            cell.segments.extend_from_slice(tail);
            cell
        }))
    }
}
