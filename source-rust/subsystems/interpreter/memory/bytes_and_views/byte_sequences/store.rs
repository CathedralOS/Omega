use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::write::MutableByteSequenceStorage;
use semantic_vocabulary::IntegerValue;
use terminal_psi::{Operation, OperationKind, OperationResult};

impl TerminalExecution<'_> {
    pub(crate) fn execute_byte_sequence_store(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => ByteSequenceStore { destination, source, length, .. });
        if operation.result != OperationResult::Unit || source == destination {
            return Err(malformed());
        }
        let binding = self.byte_sequence_values.require(destination)?;
        let value = self.structural_value(*destination)?;
        let (owner, capacity) = match binding {
            ByteSequenceBinding::MutableField {
                field, capacity, ..
            } => {
                binding.validate_mutable_referent(self, value)?;
                (MutableByteSequenceStorage::Field(field.clone()), *capacity)
            }
            ByteSequenceBinding::MutableOwner { home, capacity, .. } => {
                binding.validate_mutable_referent(self, value)?;
                (MutableByteSequenceStorage::Owned(home.clone()), *capacity)
            }
            ByteSequenceBinding::Immutable(_) => {
                let (owner, _) = self.mutable_byte_sequence_storage(*destination)?;
                let terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
                ) = self.structural_declaration(value.structural_type)?.shape
                else {
                    return Err(malformed());
                };
                (owner, capacity)
            }
            ByteSequenceBinding::Representation(_) | ByteSequenceBinding::MutableArray { .. } => {
                return Err(malformed());
            }
        };
        let TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(length),
            ..
        } = self.values.get(length).ok_or(malformed())?
        else {
            return Err(malformed());
        };
        let bytes = self.byte_sequence_values.require(source)?.snapshot(self)?;
        if bytes.len() as u128 != *length || *length > u128::from(capacity) {
            return Err(malformed());
        }
        match owner {
            MutableByteSequenceStorage::Field(field) => {
                self.structural_byte_sequence_fields
                    .insert(field.clone(), ByteSequenceBinding::Immutable(bytes))?;
                self.invalidate_stored_provenance(&field.parent);
            }
            MutableByteSequenceStorage::Owned(home) => {
                *self.byte_owner_bytes_mut(&home)? = bytes.owned_snapshot();
            }
            MutableByteSequenceStorage::Array { .. }
            | MutableByteSequenceStorage::Representation(_) => return Err(malformed()),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::{
        TerminalBoundaryStorageValue, TerminalScalarValue, TerminalStorageContents,
        TerminalStructuralContents, TerminalStructuralInputs, TerminalStructuralValue,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ObligationId, OperationId, PlaceId,
        StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BoundaryParameterKind, ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
    };

    #[test]
    fn byte_store_checks_length_before_replacing_the_owner() {
        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let ty = StructuralTypeId::new(1).unwrap();
        let destination = PlaceId::new(1).unwrap();
        let source = PlaceId::new(2).unwrap();
        let length = ValueId::new(1).unwrap();
        let multiplicity = StructuralMultiplicity::Unrestricted;
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: ty,
                identity: terminal_psi::TerminalIdentityIndex(0),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity,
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
        let machine = &mut module.machines[0];
        let mut arguments = Vec::new();
        let mut contents = Vec::new();
        for (position, place, bytes) in [(0, destination, b"old"), (1, source, b"new")] {
            machine
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            machine
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position,
                    structural_type: ty,
                    multiplicity,
                    access: StructuralAccess::Owned,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                });
            arguments.push(TerminalStructuralValue::minted(
                u64::from(position) + 1,
                ty,
                Vec::new(),
            ));
            contents.push(TerminalStructuralContents {
                argument_index: position,
                values: vec![TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Bytes(Arc::from(bytes.as_slice())),
                }],
            });
        }
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            TerminalStructuralInputs {
                arguments: &arguments,
                contents: &contents,
                ..Default::default()
            },
            None,
            None,
        )
        .unwrap();
        let operation = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::ByteSequenceStore {
                destination,
                source,
                length,
                obligation: ObligationId::new(1).unwrap(),
            },
        );
        for (bits, count, expected) in [
            (32, 3, Err(malformed())),
            (64, 2, Err(malformed())),
            (64, 3, Ok(())),
        ] {
            execution
                .values
                .insert(
                    length,
                    TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
                        value: IntegerValue::Unsigned(count),
                    },
                )
                .unwrap();
            assert_eq!(execution.execute_byte_sequence_store(&operation), expected);
            let stored = execution
                .byte_sequence_values
                .require(&destination)
                .unwrap()
                .immutable()
                .unwrap();
            assert_eq!(
                stored.bytes(),
                if expected.is_ok() { b"new" } else { b"old" }
            );
        }
    }
}
