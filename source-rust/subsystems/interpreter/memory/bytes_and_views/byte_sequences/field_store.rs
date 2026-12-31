// Executes whole-field stores on bounded byte-sequence and shared byte-view fields and resolves inline byte-field carriers with claim-disjointness checks.

use semantic_vocabulary::{PlaceId, StructuralFieldId};
use terminal_psi::{
    ByteSequenceCarrier, Operation, OperationKind, OperationResult, StructuralAccess,
    StructuralPathSegment, StructuralTypeShape, live_field_by_id,
};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralByteSequenceRuntimeField, StructuralRuntimePlace};
use crate::engine::custody::{literal_fixed_array, project_structural_value};
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::byte_sequences::binding::ByteSequenceBinding;

#[derive(PartialEq, Eq)]
enum FieldAccess {
    Read,    // Shared read of byte contents.
    Write,   // Exclusive mutation of an inline bounded byte field or view slot.
    Length,  // Metadata-only length query; permitted on non-referent write-only borrows.
    Release, // Descriptor release; allowed on a claimed packed record if all live claims name disjoint sibling fields.
}

impl TerminalExecution<'_> {
    pub(crate) fn byte_field_length_home(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: StructuralFieldId,
    ) -> Result<(StructuralByteSequenceRuntimeField, Option<u64>), TerminalInterpretError> {
        let (cell, carrier) =
            self.resolve_byte_field_carrier(root, path, field, FieldAccess::Length)?;
        let capacity = match carrier {
            ByteSequenceCarrier::BorrowedView { .. } => None,
            ByteSequenceCarrier::BoundedView { capacity, .. }
            | ByteSequenceCarrier::BoundedOwned { capacity } => Some(capacity),
        };
        Ok((cell, capacity))
    }

    pub(crate) fn execute_structural_byte_sequence_field_store(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => StructuralByteSequenceFieldStore {
            destination, path, field, source, length, ..
        });
        if operation.result != OperationResult::Unit || destination == source {
            return Err(malformed());
        }
        let (destination_field, capacity) =
            self.resolve_structural_byte_sequence_field(*destination, path, *field, true)?;
        if crate::engine::custody::place_is_claimed(&self.live_claims, *source) {
            return Err(malformed());
        }
        let length = self.byte_store_length(*length, capacity)?;
        let source_value = self.structural_value(*source)?;
        if !source_value.projected_qualifications.is_empty()
            || !matches!(self.structural_types().get(&source_value.structural_type), Some(declaration)
                    if declaration.shape.is_borrowed_byte_view()
                        || declaration.shape.is_bounded_owned_byte_sequence())
        {
            return Err(malformed());
        }
        let binding = self.byte_sequence_values.require(source)?;
        let bytes = binding.snapshot(self)?;
        if !binding.matches_shared_home(source_value) || bytes.len() != length {
            return Err(malformed());
        }
        let parent = destination_field.parent.clone();
        self.require_guest_storage_mutation(&parent)?;
        self.structural_byte_sequence_fields
            .insert(destination_field, ByteSequenceBinding::Immutable(bytes))?;
        self.invalidate_stored_provenance(&parent);
        Ok(())
    }

    pub(crate) fn resolve_structural_byte_sequence_field(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: StructuralFieldId,
        requires_mutation: bool,
    ) -> Result<(StructuralByteSequenceRuntimeField, u64), TerminalInterpretError> {
        let (cell, carrier) =
            self.resolve_structural_byte_field_carrier(root, path, field, requires_mutation)?;
        let ByteSequenceCarrier::BoundedOwned { capacity } = carrier else {
            return Err(malformed());
        };
        Ok((cell, capacity))
    }

    pub(crate) fn readable_byte_field(
        &self,
        root: semantic_vocabulary::PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
        field: semantic_vocabulary::StructuralFieldId,
    ) -> Result<(StructuralByteSequenceRuntimeField, Option<u64>), TerminalInterpretError> {
        self.read_byte_field(root, path, field, FieldAccess::Read)
    }

    pub(super) fn released_byte_field(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: StructuralFieldId,
    ) -> Result<(StructuralByteSequenceRuntimeField, Option<u64>), TerminalInterpretError> {
        self.read_byte_field(root, path, field, FieldAccess::Release)
    }

    fn read_byte_field(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: StructuralFieldId,
        purpose: FieldAccess,
    ) -> Result<(StructuralByteSequenceRuntimeField, Option<u64>), TerminalInterpretError> {
        let (cell, carrier) = self.resolve_byte_field_carrier(root, path, field, purpose)?;
        match carrier {
            ByteSequenceCarrier::BoundedOwned { capacity } => Ok((cell, Some(capacity))),
            ByteSequenceCarrier::BorrowedView {
                access:
                    None | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            } => Ok((cell, None)),
            ByteSequenceCarrier::BoundedView { access, capacity }
                if access != Some(StructuralAccess::WriteOnlyBorrow) =>
            {
                Ok((cell, Some(capacity)))
            }
            ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. } => {
                Err(malformed())
            }
        }
    }

    pub(crate) fn execute_structural_byte_view_field_store(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => StructuralByteViewFieldStore {
            destination, path, field, source, ..
        });
        if operation.result != OperationResult::Unit || destination == source {
            return Err(malformed());
        }
        let shared_view = ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        };
        let destination_field = match field {
            Some(field) => {
                let (destination_field, carrier) =
                    self.resolve_structural_byte_field_carrier(*destination, path, *field, true)?;
                if carrier != shared_view {
                    return Err(malformed());
                }
                Some(destination_field)
            }
            None => {
                let home = self.structural_value(*destination)?;
                if crate::engine::custody::place_is_claimed(&self.live_claims, *destination)
                    || !path.is_empty()
                    || !home.path.is_empty()
                    || !matches!(self.structural_types().get(&home.structural_type),
            Some(declaration) if declaration.shape.is_shared_readable_byte_view())
                {
                    return Err(malformed());
                }
                None
            }
        };
        if crate::engine::custody::place_is_claimed(&self.live_claims, *source) {
            return Err(malformed());
        }
        let source_value = self.structural_value(*source)?;
        if !source_value.path.is_empty()
            || !matches!(self.structural_types().get(&source_value.structural_type),
        Some(declaration) if declaration.shape.is_borrowed_byte_view())
        {
            return Err(malformed());
        }
        let view = self.byte_sequence_values.require(source)?;
        if !view.matches_shared_home(source_value) {
            return Err(malformed());
        }
        let view = view.clone();
        match destination_field {
            Some(destination_field) => {
                let types = self.structural_types();
                let selected = terminal_semantics::projected_field_declaration(
                    types,
                    self.live_structural_type(*destination)?,
                    path,
                    destination_field.field,
                )
                .ok_or_else(malformed)?;
                let restored = if let Some(carrier) =
                    terminal_semantics::inline_carrier_declaration(types.values(), selected)
                {
                    // The resolved receiver still owns its physical field path.
                    let trailing_case = match path.last() {
                        Some(StructuralPathSegment::Case(case)) => Some(*case),
                        _ => None,
                    };
                    let mut hole_path = Vec::with_capacity(
                        destination_field.parent.path.len()
                            + 1
                            + usize::from(trailing_case.is_some()),
                    );
                    hole_path.extend_from_slice(&destination_field.parent.path);
                    if let Some(case) = trailing_case {
                        hole_path.push(StructuralPathSegment::Case(case));
                    }
                    hole_path.push(StructuralPathSegment::Field(selected.identity));
                    let hole = StructuralRuntimePlace {
                        opaque_identity: destination_field.parent.opaque_identity,
                        path: hole_path,
                    };
                    let mut frontier = self.live_affine_frontier.clone();
                    self.restore_store_frontier(
                        &mut frontier,
                        *destination,
                        path,
                        &hole,
                        carrier.id,
                    )?;
                    Some(frontier)
                } else {
                    None
                };
                let parent = destination_field.parent.clone();
                self.require_guest_storage_mutation(&parent)?;
                self.structural_byte_sequence_fields
                    .insert(destination_field, view)?;
                self.invalidate_stored_provenance(&parent);
                if let Some(frontier) = restored {
                    self.live_affine_frontier = frontier;
                }
            }
            None => {
                let home = self.structural_value(*destination)?;
                self.byte_sequence_values
                    .insert(*destination, view.with_descriptor_home(home.clone()))?;
            }
        }
        Ok(())
    }

    pub(crate) fn resolve_structural_byte_field_carrier(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: StructuralFieldId,
        requires_mutation: bool,
    ) -> Result<(StructuralByteSequenceRuntimeField, ByteSequenceCarrier), TerminalInterpretError>
    {
        let purpose = if requires_mutation {
            FieldAccess::Write
        } else {
            FieldAccess::Read
        };
        self.resolve_byte_field_carrier(root, path, field, purpose)
    }

    fn resolve_byte_field_carrier(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: StructuralFieldId,
        purpose: FieldAccess,
    ) -> Result<(StructuralByteSequenceRuntimeField, ByteSequenceCarrier), TerminalInterpretError>
    {
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let requires_mutation = purpose == FieldAccess::Write;
        let length_metadata = purpose == FieldAccess::Length;
        let claimed = crate::engine::custody::place_is_claimed(&self.live_claims, root);
        if claimed && (purpose != FieldAccess::Release || !path.is_empty()) {
            return Err(malformed());
        }
        let (access, parameter_root) = if let Some(parameter) =
            body.structural_parameter(machine, root)
        {
            (parameter.access, true)
        } else {
            let declaration = machine.structural_place(root).ok_or(malformed())?;
            let semantic_vocabulary::StructuralPlaceKind::OperationResult {
                structural_type, ..
            } = declaration.kind
            else {
                return Err(malformed());
            };
            if !self
                .structural_values
                .get(&root)
                .is_some_and(|value| value.structural_type == structural_type)
            {
                return Err(malformed());
            }
            (StructuralAccess::Owned, false)
        };
        if length_metadata
            && access == StructuralAccess::WriteOnlyBorrow
            && path.contains(&StructuralPathSegment::Referent)
        {
            return Err(malformed());
        }
        let (carrier_path, selected_case) = match path.split_last() {
            Some((StructuralPathSegment::Case(case), prefix)) => (prefix, Some(*case)),
            _ => (path, None),
        };
        let parent = if let Some(view) = self.element_view_values.get(&root) {
            if parameter_root && requires_mutation && access != StructuralAccess::MutableBorrow {
                return Err(malformed());
            }
            let descriptor_type = self.live_structural_type(root)?;
            let StructuralTypeShape::ElementView { element, .. } =
                self.structural_declaration(descriptor_type)?.shape
            else {
                return Err(malformed());
            };
            let types = self.structural_types();
            let (collection, selected_path) =
                view.structural_projection(&types, carrier_path, requires_mutation)?;
            let (backing_element, _) = literal_fixed_array(&types, collection.structural_type)?;
            if element != backing_element {
                return Err(malformed());
            }
            project_structural_value(&types, &collection, &selected_path)?
        } else {
            let requested = if requires_mutation
                || (length_metadata && access == StructuralAccess::WriteOnlyBorrow)
            {
                StructuralAccess::WriteOnlyBorrow
            } else {
                StructuralAccess::SharedBorrow
            };
            if !crate::storage::reference::access_covers(access, requested) {
                return Err(malformed());
            }
            self.resolve_live_projection(root, carrier_path, requested)?
        };
        let parent_place = StructuralRuntimePlace::from(&parent);
        let (fields, namespace) =
            self.active_field_declarations(parent.structural_type, &parent_place, selected_case)?;
        let field_declaration = live_field_by_id(fields, field).ok_or(malformed())?;
        let carrier = field_declaration
            .field_type
            .byte_sequence_carrier()
            .ok_or(malformed())?;
        if claimed {
            // Release checks the stored descriptor, without accessing the
            // referent. Prove every live claim starts in a different field
            // of the same inline record. A whole or unknown claim overlaps.
            if !carrier.is_shared_readable_view()
                || parameter_root
                || !matches!(
                    self.structural_declaration(parent.structural_type)?.shape,
                    StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                        ..
                    }
                )
                || !self
                    .live_claims
                    .values()
                    .filter(|claim| claim.place == Some(root))
                    .all(|claim| {
                        disjoint_field_claim(fields, field_declaration.identity, &claim.path)
                    })
            {
                return Err(malformed());
            }
        }
        Ok((
            StructuralByteSequenceRuntimeField {
                parent: parent_place,
                namespace,
                field,
            },
            carrier,
        ))
    }
}

fn disjoint_field_claim(
    fields: &[terminal_psi::StructuralFieldDeclaration],
    releasing: terminal_psi::TerminalIdentityIndex,
    claim: &[StructuralPathSegment],
) -> bool {
    matches!(claim.first(), Some(StructuralPathSegment::Field(other))
        if *other != releasing && terminal_psi::live_field_by_identity(fields, *other).is_some())
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, TerminalIdentityIndex,
    };

    #[test]
    fn release_requires_a_known_disjoint_sibling() {
        let field = |index: u32| StructuralFieldDeclaration {
            id: StructuralFieldId::new(u64::from(index)).unwrap(),
            declaration_identity: Default::default(),
            identity: TerminalIdentityIndex(index),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            inline_carrier: None,
            storage: None,
        };
        let fields = [field(1), field(2)];
        let allowed = |path: &[StructuralPathSegment]| {
            disjoint_field_claim(&fields, fields[0].identity, path)
        };
        let path = |index| StructuralPathSegment::Field(TerminalIdentityIndex(index));
        assert!(allowed(&[path(2)]));
        assert!(!allowed(&[]));
        assert!(!allowed(&[path(1)]));
        assert!(!allowed(&[path(1), path(2)]));
        assert!(!allowed(&[path(3)]));
        assert!(!allowed(&[StructuralPathSegment::Referent]));
    }
}
