// Whole-sequence replacement (`ByteSequenceStore`) into bounded owned byte sequences and mutable byte fields.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::write::MutableByteSequenceStorage;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};
use terminal_psi::{Operation, OperationKind, OperationResult};

impl TerminalExecution<'_> {
    pub(super) fn byte_store_length(
        &self,
        length_id: ValueId,
        capacity: u64,
    ) -> Result<usize, TerminalInterpretError> {
        let TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(length),
        } = self.values.get(&length_id).ok_or(malformed())?
        else {
            return Err(malformed());
        };
        if *scalar_type != IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| malformed())?
            || *length > u128::from(capacity)
        {
            return Err(malformed());
        }
        usize::try_from(*length).map_err(|_| malformed())
    }

    pub(crate) fn execute_byte_sequence_store(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => ByteSequenceStore { destination, source, length, .. });
        if operation.result != OperationResult::Unit
            || source == destination
            || crate::engine::custody::place_is_claimed(&self.live_claims, *destination)
            || crate::engine::custody::place_is_claimed(&self.live_claims, *source)
        {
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
        // Snapshot the source before mutating the destination so reads cannot observe a partial overwrite.
        let length = self.byte_store_length(*length, capacity)?;
        let source_value = self.structural_value(*source)?;
        if !source_value.projected_qualifications.is_empty()
            || !matches!(
                self.structural_types().get(&source_value.structural_type),
                Some(declaration)
                    if declaration.shape.is_borrowed_byte_view()
                        || declaration.shape.is_bounded_owned_byte_sequence()
            )
        {
            return Err(malformed());
        }
        let source_binding = self.byte_sequence_values.require(source)?;
        if !source_binding.matches_shared_home(source_value) {
            return Err(malformed());
        }
        let bytes = source_binding.snapshot(self)?;
        if bytes.len() != length {
            return Err(malformed());
        }
        match owner {
            MutableByteSequenceStorage::Field(field) => {
                self.require_guest_storage_mutation(&field.parent)?;
                self.structural_byte_sequence_fields
                    .insert(field.clone(), ByteSequenceBinding::Immutable(bytes))?;
                self.invalidate_stored_provenance(&field.parent);
            }
            MutableByteSequenceStorage::Owned(home) => {
                self.byte_owner_bytes_mut(&home)?.replace_contents(bytes);
            }
            MutableByteSequenceStorage::Array { .. }
            | MutableByteSequenceStorage::Representation(_) => return Err(malformed()),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ByteSequenceBinding, Operation, OperationKind, OperationResult, TerminalExecution,
        TerminalInterpretError,
    };
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::byte_sequences::{ByteSequenceView, storage::ByteSequenceStorage};
    use crate::{TerminalScalarValue, TerminalStructuralInputs, TerminalStructuralValue};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ObligationId, OperationId, PlaceId,
        StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BoundaryParameterKind, ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
    };

    fn owned_bytes(destination: PlaceId, source: PlaceId) -> TerminalExecution<'static> {
        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let multiplicity = StructuralMultiplicity::Unrestricted;
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: structural_type_id,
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
        for (position, place) in [(0, destination), (1, source)] {
            machine
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            machine
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position,
                    structural_type: structural_type_id,
                    multiplicity,
                    access: StructuralAccess::Owned,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            arguments.push(TerminalStructuralValue::minted(
                u64::from(position) + 1,
                structural_type_id,
                Vec::new(),
            ));
        }
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            TerminalStructuralInputs {
                arguments: &arguments,
                ..Default::default()
            },
            None,
            None,
        )
        .unwrap();
        // Populate the owned byte bindings as they would be at a store in a callee.
        for (place, bytes) in [(destination, b"old"), (source, b"new")] {
            let view = ByteSequenceView::new(ByteSequenceStorage::copy(bytes, None).unwrap())
                .with_descriptor_home(execution.structural_value(place).unwrap().clone());
            execution
                .byte_sequence_values
                .insert(place, ByteSequenceBinding::Immutable(view))
                .unwrap();
        }
        execution
    }

    #[test]
    fn byte_owner_rejects_detached_and_foreign_views() {
        let destination = PlaceId::new(1).unwrap();
        let source = PlaceId::new(2).unwrap();
        let mut execution = owned_bytes(destination, source);
        let foreign = execution
            .byte_sequence_values
            .require(&source)
            .unwrap()
            .immutable()
            .unwrap()
            .clone();
        for view in [foreign.owned_snapshot(), foreign] {
            execution
                .byte_sequence_values
                .insert(destination, ByteSequenceBinding::Immutable(view))
                .unwrap();
            assert!(execution.byte_sequence_length(destination).is_err());
            assert!(
                execution
                    .mutable_byte_sequence_storage(destination)
                    .is_err()
            );
        }
    }

    #[test]
    fn byte_store_checks_length_before_replacing_the_owner() {
        let destination = PlaceId::new(1).unwrap();
        let source = PlaceId::new(2).unwrap();
        let length = ValueId::new(1).unwrap();
        let mut execution = owned_bytes(destination, source);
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
        for (bits, count, accepted) in [
            (32, 3, false),
            (128, 3, false),
            (64, 2, false),
            (64, 3, true),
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
            let result = execution.execute_byte_sequence_store(&operation);
            if accepted {
                result.unwrap();
            } else {
                assert!(
                    matches!(
                        result,
                        Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
                    ),
                    "u{bits} count {count}: {result:?}"
                );
            }
            let stored = execution
                .byte_sequence_values
                .require(&destination)
                .unwrap()
                .immutable()
                .unwrap();
            assert!(
                stored.matches_descriptor_home(execution.structural_value(destination).unwrap())
            );
            assert_eq!(execution.byte_sequence_length(destination).unwrap(), 3);
            assert_eq!(stored.bytes(), if accepted { b"new" } else { b"old" });
        }
    }

    #[test]
    fn byte_store_rejects_claimed_source_and_host_lent_destination() {
        let destination = PlaceId::new(1).unwrap();
        let source = PlaceId::new(2).unwrap();
        let length = ValueId::new(1).unwrap();
        let mut execution = owned_bytes(destination, source);
        execution
            .values
            .insert(
                length,
                TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    value: IntegerValue::Unsigned(3),
                },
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
        // Reject when the destination is backed by an opaque host-lent atom.
        let dest_home = crate::boundary::values::StructuralRuntimePlace::from(
            execution.structural_value(destination).unwrap(),
        );
        execution
            .component_lent_host_atoms
            .insert(dest_home.clone(), ())
            .unwrap();
        assert!(matches!(
            execution.execute_byte_sequence_store(&operation),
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
            b"old"
        );
        execution.component_lent_host_atoms.remove(&dest_home);

        // Reject when the source place carries a live claim.
        let claim_id = semantic_vocabulary::ClaimId::new(1).unwrap();
        execution.live_claims.insert(
            claim_id,
            crate::engine::execution::LiveClaim::at(
                source,
                Vec::new(),
                StructuralMultiplicity::Affine,
            ),
        );
        assert!(matches!(
            execution.execute_byte_sequence_store(&operation),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        execution.live_claims.remove(&claim_id);

        // Once neither guard blocks, the store succeeds cleanly.
        execution.execute_byte_sequence_store(&operation).unwrap();
        assert_eq!(
            execution
                .byte_sequence_values
                .require(&destination)
                .unwrap()
                .immutable()
                .unwrap()
                .bytes(),
            b"new"
        );
    }
}
