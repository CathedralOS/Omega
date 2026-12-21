// Byte-level length queries, indexed reads, and little-endian scalar writes (u8/u32/u64) into mutable byte sequences.

use semantic_vocabulary::{IntegerSign, IntegerType, PlaceId, ValueId};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity,
};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralByteSequenceRuntimeField;
use crate::engine::custody::whole_path_discard;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::{ByteOwnerHome, ByteSequenceBinding};
use terminal_semantics::descriptor_results::result_access;
use terminal_semantics::view_descriptor_parameter;

pub(crate) enum MutableByteSequenceStorage {
    Owned(ByteOwnerHome),
    Field(StructuralByteSequenceRuntimeField),
    Array {
        backing: crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage,
        offset: u64,
    },
    Representation(std::sync::Arc<crate::storage::element_views::ElementView>),
}

impl TerminalExecution<'_> {
    pub(crate) fn mutable_byte_sequence_storage(
        &self,
        place: PlaceId,
    ) -> Result<(MutableByteSequenceStorage, u64), TerminalInterpretError> {
        let types = self.structural_types();
        let machine = self.program.machine(self.current_machine)?;
        let result = machine
            .structural_place(place)
            .and_then(|declaration| declaration.kind.as_operation_result());
        let owned_type = machine
            .structural_parameter(place)
            .filter(|parameter| parameter.access == StructuralAccess::Owned)
            .map(|parameter| parameter.structural_type)
            .or_else(|| result.map(|(_, structural_type)| structural_type));
        if owned_type.is_some_and(|structural_type| {
            types
                .get(&structural_type)
                .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence())
        }) {
            return self.owned_byte_sequence_storage(place);
        }
        let (structural_type, qualifications, projected_qualifications) =
            if let Some((producer, structural_type)) = result {
                let operation = machine.operation(producer).ok_or(malformed())?;
                let result = operation.result.structural().ok_or(malformed())?;
                if result_access(types, result) != Some(StructuralAccess::MutableBorrow)
                    || result.place != place
                    || result.structural_type != structural_type
                    || result.multiplicity != StructuralMultiplicity::Affine
                    || !result.qualification_establishments.is_empty()
                    || !result.claims.is_empty()
                    || !self
                        .live_affine_frontier
                        .contains(&whole_path_discard(place, structural_type))
                {
                    return Err(malformed());
                }
                (
                    structural_type,
                    &result.qualifications,
                    &result.projected_qualifications,
                )
            } else {
                let parameter = machine.structural_parameter(place).ok_or(malformed())?;
                if parameter.access != StructuralAccess::MutableBorrow
                    || (parameter.multiplicity != StructuralMultiplicity::Unrestricted
                        && !view_descriptor_parameter(parameter, types))
                {
                    return Err(malformed());
                }
                (
                    parameter.structural_type,
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                )
            };
        let declaration = types.get(&structural_type);
        let bounded_owner = declaration
            .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence());
        if terminal_semantics::byte_qualification_predicates_in(
            self.program.catalogs.types.structural_domains.iter(),
            structural_type,
            qualifications,
        )
        .is_none()
            || !projected_qualifications.is_empty()
            || crate::engine::custody::place_is_claimed(&self.live_claims, place)
        {
            return Err(malformed());
        }
        let value = self.structural_value(place)?;
        if value.structural_type != structural_type
            || !declaration.is_some_and(|declaration| {
                declaration.shape.is_borrowed_byte_carrier() || bounded_owner
            })
        {
            return Err(malformed());
        }
        let argument = StructuralArgument::whole(place, StructuralAccess::MutableBorrow);
        let binding = &self.byte_descriptor_binding(&argument, value)?;
        binding.validate_mutable_referent(self, value)?;
        if let ByteSequenceBinding::MutableArray {
            array,
            array_type,
            offset,
            length: window_length,
            ..
        } = binding
        {
            let length = self
                .checked_byte_array_extent(array, *array_type)
                .ok_or(malformed())?;
            if self.stored_byte_array_length(array)? as u128 != u128::from(length) {
                return Err(malformed());
            }
            return Ok((
                MutableByteSequenceStorage::Array {
                    backing: array.clone(),
                    offset: *offset,
                },
                *window_length,
            ));
        }
        if let ByteSequenceBinding::Representation(view) = binding {
            if view.access() != StructuralAccess::MutableBorrow {
                return Err(malformed());
            }
            return Ok((
                MutableByteSequenceStorage::Representation(std::sync::Arc::clone(view)),
                u64::try_from(view.len()).map_err(|_| malformed())?,
            ));
        }
        let storage = match binding {
            ByteSequenceBinding::MutableField { field, .. } => {
                MutableByteSequenceStorage::Field(field.clone())
            }
            ByteSequenceBinding::MutableOwner { home, .. } => {
                MutableByteSequenceStorage::Owned(home.clone())
            }
            ByteSequenceBinding::Representation(_) => return Err(malformed()),
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::MutableArray { .. } => {
                return Err(malformed());
            }
        };
        let (bytes, _) = self.exclusive_owner_bytes(binding)?;
        Ok((
            storage,
            u64::try_from(bytes.len()).map_err(|_| malformed())?,
        ))
    }

    fn owned_byte_sequence_storage(
        &self,
        place: PlaceId,
    ) -> Result<(MutableByteSequenceStorage, u64), TerminalInterpretError> {
        let machine = self.program.machine(self.current_machine)?;
        let (structural_type, qualifications, projected_qualifications, multiplicity) =
            if let Some(parameter) = machine.structural_parameter(place) {
                if parameter.access != StructuralAccess::Owned {
                    return Err(malformed());
                }
                (
                    parameter.structural_type,
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                    parameter.multiplicity,
                )
            } else {
                let declaration = machine.structural_place(place).ok_or(malformed())?;
                let (producer, structural_type) =
                    declaration.kind.as_operation_result().ok_or(malformed())?;
                let operation = machine.operation(producer).ok_or(malformed())?;
                let result = operation.result.structural().ok_or(malformed())?;
                if !matches!(
                    operation.kind,
                    OperationKind::EstablishByteSequenceConcatenation { .. }
                ) || result.place != place
                    || result.structural_type != structural_type
                    || !result.qualification_establishments.is_empty()
                    || !result.claims.is_empty()
                {
                    return Err(malformed());
                }
                (
                    structural_type,
                    &result.qualifications,
                    &result.projected_qualifications,
                    result.multiplicity,
                )
            };
        let value = self.structural_value(place)?;
        if multiplicity != StructuralMultiplicity::Unrestricted
            || !projected_qualifications.is_empty()
            || value.structural_type != structural_type
            || &value.qualifications != qualifications
            || !value.path.is_empty()
            || crate::engine::custody::place_is_claimed(&self.live_claims, place)
            || self.live_affine_discard_at(place).is_some()
            || terminal_semantics::byte_qualification_predicates_in(
                self.program.catalogs.types.structural_domains.iter(),
                structural_type,
                qualifications,
            )
            .is_none()
        {
            return Err(malformed());
        }
        let terminal_psi::StructuralTypeShape::ByteSequence(
            terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
        ) = self.structural_declaration(structural_type)?.shape
        else {
            return Err(malformed());
        };
        let bytes = self.byte_sequence_values.require(&place)?.immutable()?;
        let length = u64::try_from(bytes.len()).map_err(|_| malformed())?;
        if length > capacity {
            return Err(malformed());
        }
        Ok((
            MutableByteSequenceStorage::Owned(ByteOwnerHome::Frame {
                depth: self.call_stack.current(),
                machine: self.current_machine,
                place,
            }),
            length,
        ))
    }

    pub(crate) fn byte_sequence_length(
        &self,
        source: PlaceId,
    ) -> Result<u64, TerminalInterpretError> {
        match crate::engine::custody::verified_structural_place(&self.byte_sequence_values, source)?
        {
            ByteSequenceBinding::Immutable(view) => {
                u64::try_from(view.len()).map_err(|_| malformed())
            }
            binding @ ByteSequenceBinding::Representation(_) => {
                self.byte_descriptor_length(binding, self.structural_value(source)?)
            }
            ByteSequenceBinding::MutableField { .. }
            | ByteSequenceBinding::MutableArray { .. }
            | ByteSequenceBinding::MutableOwner { .. } => self
                .mutable_byte_sequence_storage(source)
                .map(|(_, length)| length),
        }
    }

    pub(crate) fn byte_sequence_read(
        &self,
        source: &StructuralArgument,
        index: u64,
        observed_length: u64,
    ) -> Result<u8, TerminalInterpretError> {
        let (selected, binding) = self.readable_byte_descriptor(source)?;
        if self.byte_descriptor_length(&binding, &selected)? != observed_length
            || index >= observed_length
        {
            return Err(malformed());
        }
        let index = usize::try_from(index).map_err(|_| malformed())?;
        match &binding {
            ByteSequenceBinding::MutableArray { array, offset, .. } => {
                let index = usize::try_from(*offset)
                    .ok()
                    .and_then(|offset| offset.checked_add(index))
                    .ok_or(malformed())?;
                self.stored_byte_array_read(array, index)
            }
            ByteSequenceBinding::MutableField { .. } | ByteSequenceBinding::MutableOwner { .. } => {
                self.exclusive_owner_bytes(&binding)?
                    .0
                    .get(index)
                    .copied()
                    .ok_or(malformed())
            }
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                binding.read_view(self)?.read(index)
            }
        }
    }

    pub(crate) fn execute_byte_sequence_write(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        let OperationKind::ByteSequenceWrite {
            destination,
            index,
            value,
            length,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        if operation.result != OperationResult::Unit {
            return Err(malformed());
        }
        let byte_index = self.byte_sequence_unsigned_operand(*index, 64)?;
        let claimed_length = self.byte_sequence_unsigned_operand(*length, 64)?;
        let (width, raw_value): (u64, u64) = match self.scalar_value(*value)? {
            crate::TerminalScalarValue::Integer {
                scalar_type,
                value: semantic_vocabulary::IntegerValue::Unsigned(raw),
            } if scalar_type.sign() == IntegerSign::Unsigned
                && !scalar_type.is_address()
                && scalar_type.admits(semantic_vocabulary::IntegerValue::Unsigned(raw)) =>
            {
                let width = match scalar_type.bits() {
                    Some(8) => 1,
                    Some(32) => 4,
                    Some(64) => 8,
                    _ => return Err(malformed()),
                };
                (width, u64::try_from(raw).map_err(|_| malformed())?)
            }
            crate::TerminalScalarValue::BooleanBits(_, _)
            | crate::TerminalScalarValue::Integer { .. }
            | crate::TerminalScalarValue::WideInteger { .. }
            | crate::TerminalScalarValue::IeeeFloat(_)
            | crate::TerminalScalarValue::Callable { .. }
            | crate::TerminalScalarValue::HostAddress { .. }
            | crate::TerminalScalarValue::UndeterminedNaN(_) => return Err(malformed()),
        };
        // Projected destinations resolve through live projection and write byte-by-byte through
        // `write_retained_byte`, bypassing whole-place storage lookup.
        if !destination.path.is_empty() {
            self.validate_descriptor_borrow(destination, StructuralAccess::MutableBorrow)?;
            let selected = self.resolve_live_projection(
                destination.place,
                &destination.path,
                StructuralAccess::MutableBorrow,
            )?;
            if !self
                .structural_types()
                .get(&selected.structural_type)
                .is_some_and(|declaration| declaration.shape.is_borrowed_byte_carrier())
            {
                return Err(malformed());
            }
            let binding = self.byte_descriptor_binding(destination, &selected)?;
            binding.validate_mutable_referent(self, &selected)?;
            let current_length = self.byte_descriptor_length(&binding, &selected)?;
            if claimed_length != current_length
                || byte_index
                    .checked_add(width)
                    .is_none_or(|end| end > current_length)
            {
                return Err(malformed());
            }
            if let ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } = &binding
            {
                checked_array_write_end(
                    *offset,
                    byte_index,
                    width,
                    Some(*length),
                    self.stored_byte_array_length(array)?,
                )?;
            }
            // Multi-byte unsigned writes (`u32`/`u64`) are serialized in little-endian byte order.
            for offset in 0..width {
                let byte = ((raw_value >> (offset * 8)) & 0xff) as u8;
                self.write_retained_byte(
                    &binding,
                    usize::try_from(byte_index + offset).map_err(|_| malformed())?,
                    byte,
                )?;
            }
            return Ok(());
        }
        let (storage, current_length) = self.mutable_byte_sequence_storage(destination.place)?;
        if claimed_length != current_length
            || byte_index
                .checked_add(width)
                .is_none_or(|end| end > current_length)
        {
            return Err(malformed());
        }
        match storage {
            MutableByteSequenceStorage::Owned(home) => {
                let bytes = self.byte_owner_bytes_mut(&home)?;
                for offset in 0..width {
                    let byte = ((raw_value >> (offset * 8)) & 0xff) as u8;
                    bytes.replace_byte(
                        usize::try_from(byte_index + offset).map_err(|_| malformed())?,
                        byte,
                    )?;
                }
            }
            MutableByteSequenceStorage::Field(field) => {
                self.require_guest_storage_mutation(&field.parent)?;
                let bytes = self
                    .structural_byte_sequence_fields
                    .get_mut(&field)
                    .ok_or(malformed())?
                    .immutable_mut()?;
                for offset in 0..width {
                    let byte = ((raw_value >> (offset * 8)) & 0xff) as u8;
                    bytes.replace_byte(
                        usize::try_from(byte_index + offset).map_err(|_| malformed())?,
                        byte,
                    )?;
                }
                self.invalidate_stored_provenance(&field.parent);
            }
            MutableByteSequenceStorage::Array { backing, offset } => {
                checked_array_write_end(
                    offset,
                    byte_index,
                    width,
                    None,
                    self.stored_byte_array_length(&backing)?,
                )?;
                for lane in 0..width {
                    let index =
                        usize::try_from(offset.checked_add(byte_index + lane).ok_or(malformed())?)
                            .map_err(|_| malformed())?;
                    let byte = ((raw_value >> (lane * 8)) & 0xff) as u8;
                    self.stored_byte_array_write(&backing, index, byte)?;
                }
            }
            MutableByteSequenceStorage::Representation(view) => {
                let byte_type =
                    IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
                for lane in 0..width {
                    let byte = ((raw_value >> (lane * 8)) & 0xff) as u8;
                    let scalar = crate::TerminalScalarValue::Integer {
                        scalar_type: byte_type,
                        value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte)),
                    };
                    self.write_representation_element(
                        &view,
                        usize::try_from(byte_index + lane).map_err(|_| malformed())?,
                        &[],
                        scalar,
                    )?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn write_retained_byte(
        &mut self,
        binding: &ByteSequenceBinding,
        index: usize,
        value: u8,
    ) -> Result<(), TerminalInterpretError> {
        match binding {
            ByteSequenceBinding::MutableArray {
                array,
                offset,
                length,
                ..
            } => {
                if u64::try_from(index).map_err(|_| malformed())? >= *length {
                    return Err(malformed());
                }
                let offset = usize::try_from(*offset).map_err(|_| malformed())?;
                self.stored_byte_array_write(
                    array,
                    offset.checked_add(index).ok_or(malformed())?,
                    value,
                )
            }
            ByteSequenceBinding::MutableOwner { home, .. } => {
                self.byte_owner_bytes_mut(home)?.replace_byte(index, value)
            }
            ByteSequenceBinding::MutableField { field, .. } => {
                self.require_guest_storage_mutation(&field.parent)?;
                self.structural_byte_sequence_fields
                    .get_mut(field)
                    .ok_or(malformed())?
                    .immutable_mut()?
                    .replace_byte(index, value)?;
                self.invalidate_stored_provenance(&field.parent);
                Ok(())
            }
            ByteSequenceBinding::Representation(view)
                if view.access() == StructuralAccess::MutableBorrow =>
            {
                let scalar = crate::TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, 8)
                        .map_err(|_| malformed())?,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(value)),
                };
                self.write_representation_element(view, index, &[], scalar)
            }
            ByteSequenceBinding::Immutable(_) | ByteSequenceBinding::Representation(_) => {
                Err(malformed())
            }
        }
    }

    fn byte_sequence_unsigned_operand(
        &self,
        operand: ValueId,
        bits: u16,
    ) -> Result<u64, TerminalInterpretError> {
        self.unsigned_integer_value(
            operand,
            IntegerType::new(IntegerSign::Unsigned, bits).map_err(|_| malformed())?,
        )
    }
}

fn checked_array_write_end(
    offset: u64,
    byte_index: u64,
    width: u64,
    window_length: Option<u64>,
    backing_length: usize,
) -> Result<usize, TerminalInterpretError> {
    let end = byte_index.checked_add(width).ok_or(malformed())?;
    if window_length.is_some_and(|length| end > length) {
        return Err(malformed());
    }
    let abs_end = offset
        .checked_add(end)
        .and_then(|value| usize::try_from(value).ok())
        .ok_or(malformed())?;
    if abs_end > backing_length {
        return Err(malformed());
    }
    Ok(abs_end)
}

#[cfg(test)]
mod tests {
    use super::checked_array_write_end;

    #[test]
    fn array_write_preflight_rejects_partial_overrun_and_offset_overflow() {
        assert_eq!(checked_array_write_end(4, 2, 4, Some(8), 10).unwrap(), 10);
        assert!(checked_array_write_end(4, 2, 4, Some(8), 9).is_err());
        assert!(checked_array_write_end(4, 6, 4, Some(8), 16).is_err());
        assert!(checked_array_write_end(u64::MAX - 2, 0, 4, None, usize::MAX).is_err());
        assert!(checked_array_write_end(0, u64::MAX - 1, 4, None, usize::MAX).is_err());
    }

    #[test]
    fn byte_sequence_write_rejects_out_of_range_unsigned_values() {
        use super::*;
        use crate::engine::calls::frames::tests::empty_program;
        use crate::storage::byte_sequences::{ByteSequenceView, storage::ByteSequenceStorage};
        use crate::{TerminalScalarValue, TerminalStructuralInputs, TerminalStructuralValue};
        use semantic_vocabulary::{
            IntegerValue, ObligationId, OperationId, StructuralTypeId, ValueId,
        };
        use std::sync::Arc;
        use terminal_psi::{
            BoundaryParameterKind, ByteSequenceCarrier, StructuralParameterDeclaration,
            StructuralTypeDeclaration, StructuralTypeShape,
        };

        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let ty = StructuralTypeId::new(1).unwrap();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: ty,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity: 4,
                }),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let destination = PlaceId::new(1).unwrap();
        module.machines[0]
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        module.machines[0]
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: destination,
                position: 0,
                structural_type: ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });
        let args = [TerminalStructuralValue::minted(1, ty, Vec::new())];
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            TerminalStructuralInputs {
                arguments: &args,
                ..Default::default()
            },
            None,
            None,
        )
        .unwrap();
        execution
            .byte_sequence_values
            .insert(
                destination,
                ByteSequenceBinding::Immutable(ByteSequenceView::new(
                    ByteSequenceStorage::copy(b"abcd", None).unwrap(),
                )),
            )
            .unwrap();
        let index_id = ValueId::new(1).unwrap();
        let length_id = ValueId::new(2).unwrap();
        let value_id = ValueId::new(3).unwrap();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        execution
            .values
            .insert(
                index_id,
                TerminalScalarValue::Integer {
                    scalar_type: u64_ty,
                    value: IntegerValue::Unsigned(0),
                },
            )
            .unwrap();
        execution
            .values
            .insert(
                length_id,
                TerminalScalarValue::Integer {
                    scalar_type: u64_ty,
                    value: IntegerValue::Unsigned(4),
                },
            )
            .unwrap();
        execution
            .values
            .insert(
                value_id,
                TerminalScalarValue::Integer {
                    scalar_type: u8_ty,
                    value: IntegerValue::Unsigned(300),
                },
            )
            .unwrap();
        let op = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::ByteSequenceWrite {
                destination: StructuralArgument::whole(
                    destination,
                    StructuralAccess::MutableBorrow,
                ),
                index: index_id,
                value: value_id,
                length: length_id,
                obligation: ObligationId::new(1).unwrap(),
            },
        );
        assert!(execution.execute_byte_sequence_write(&op).is_err());
        assert_eq!(
            execution
                .byte_sequence_values
                .require(&destination)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"abcd"
        );

        // Reject byte writes when the destination is backed by an opaque host-lent atom.
        execution
            .values
            .insert(
                value_id,
                TerminalScalarValue::Integer {
                    scalar_type: u8_ty,
                    value: IntegerValue::Unsigned(u128::from(b'Z')),
                },
            )
            .unwrap();
        let dest_home = crate::boundary::values::StructuralRuntimePlace::from(
            execution.structural_value(destination).unwrap(),
        );
        execution
            .component_lent_host_atoms
            .insert(dest_home.clone(), ())
            .unwrap();
        assert!(matches!(
            execution.execute_byte_sequence_write(&op),
            Err(TerminalInterpretError::UnsupportedSemanticVariant(_))
        ));
        assert_eq!(
            execution
                .byte_sequence_values
                .require(&destination)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"abcd"
        );
        execution.component_lent_host_atoms.remove(&dest_home);
        execution.execute_byte_sequence_write(&op).unwrap();
        assert_eq!(
            execution
                .byte_sequence_values
                .require(&destination)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"Zbcd"
        );
    }
}
