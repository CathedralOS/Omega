// Executes atomic load, store, swap, RMW, and compare-exchange operations against local or guest-atomic scalar cells.

use semantic_vocabulary::PlaceId;
use terminal_psi::{
    AtomicAccessEvent, Operation, OperationResult, StructuralAccess, StructuralPathSegment,
};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use crate::storage::primitive_storage::{PrimitiveStorageWrites, scalar_field_projection};

impl TerminalExecution<'_> {
    pub(crate) fn execute_atomic_access(
        &mut self,
        operation: &Operation,
        place: PlaceId,
        path: &[StructuralPathSegment],
        event: AtomicAccessEvent,
    ) -> Result<(), TerminalInterpretError> {
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let root = self.structural_value(place)?;
        let access = body
            .arrival_parameter(machine, place)
            .filter(|parameter| parameter.structural_type == root.structural_type)
            .map(|parameter| parameter.access)
            .or_else(|| {
                let (producer, structural_type) = body.producing_operation(machine, place)?;
                let result = producer.result.structural()?;
                (result.place == place
                    && result.structural_type == structural_type
                    && structural_type == root.structural_type)
                    .then_some(StructuralAccess::Owned)
            })
            .ok_or(malformed())?;
        if access == StructuralAccess::WriteOnlyBorrow || !event.ordering_is_legal() {
            return Err(malformed());
        }
        let (prefix, endpoint) = scalar_field_projection(path).unwrap_or((path, &[]));
        let (parent, view) =
            self.resolve_live_view_projection(place, prefix, StructuralAccess::SharedBorrow)?;
        let (storage, scalar_type) = self.atomic_cell_storage(&parent, view, endpoint)?;
        let cell =
            semantic_vocabulary::AtomicCellType::from_scalar(scalar_type).ok_or(malformed())?;
        if !event.supports_cell(cell) {
            return Err(malformed());
        }
        // Resolve aliases first. A resident scalar can invoke host code even
        // on a read. Check the exact cell before observing or staging a write.
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        use crate::storage::scalar_storage::{ScalarCell, is_guest_atomic_backing};
        let backing = match &storage.endpoint {
            PrimitiveStorageEndpoint::Scalar(home) => self.primitive_cell(home)?,
            PrimitiveStorageEndpoint::ScalarField(field) => {
                self.materialize_zeroed_overlay(field)?;
                self.scalar_field_cell(field)?
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => return Err(malformed()),
        };
        let guest_atomic = match backing {
            Some(ScalarCell::Local(_)) => true,
            Some(ScalarCell::Resident { backing, .. }) => {
                is_guest_atomic_backing(&backing, scalar_type)
            }
            None => false,
        };
        if !guest_atomic {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "atomic access requires a local scalar cell",
            ));
        }
        let operand_ref = |value| {
            self.values
                .get(&value)
                .filter(|operand: &&TerminalScalarValue| operand.scalar_type() == scalar_type)
                .ok_or(TerminalInterpretError::VerifiedValueMissing(value))
        };
        validate_atomic_event_operands(event, &operand_ref)?;
        let mut storage = Some(storage);
        let prior = if event.observes_resident() {
            let read_storage = if matches!(event, AtomicAccessEvent::Load { .. }) {
                storage.take().expect("storage present")
            } else {
                storage.as_ref().expect("storage present").clone()
            };
            let prior =
                self.read_primitive_storage(place, read_storage, scalar_type, scalar_type, false)?;
            Some(prior)
        } else {
            None
        };
        let replacement = match event {
            AtomicAccessEvent::Load { .. } => None,
            AtomicAccessEvent::Store { value, .. } | AtomicAccessEvent::Swap { value, .. } => {
                Some(operand_ref(value)?.clone())
            }
            AtomicAccessEvent::ReadModifyWrite {
                operation: arithmetic,
                operand: value,
                ..
            } => Some(
                terminal_semantics::atomic_read_modify_write(
                    arithmetic,
                    prior.clone().ok_or(malformed())?,
                    operand_ref(value)?.clone(),
                )
                .ok_or(malformed())?,
            ),
            AtomicAccessEvent::CompareExchange {
                expected,
                replacement,
                ..
            }
            | AtomicAccessEvent::CompareExchangeOnce {
                expected,
                replacement,
                ..
            } => {
                let matched = prior.as_ref().ok_or(malformed())? == operand_ref(expected)?;
                let replacement_val = operand_ref(replacement)?;
                matched.then(|| replacement_val.clone())
            }
        };
        let proposed_id = match event {
            AtomicAccessEvent::CompareExchangeOnce { replacement, .. } => Some(replacement),
            AtomicAccessEvent::Load { .. }
            | AtomicAccessEvent::Store { .. }
            | AtomicAccessEvent::ReadModifyWrite { .. }
            | AtomicAccessEvent::Swap { .. }
            | AtomicAccessEvent::CompareExchange { .. } => None,
        };
        let replaced = replacement.is_some();
        let mut writes = if let Some(value) = replacement {
            let mut writes = PrimitiveStorageWrites::default();
            writes.stage(
                self,
                place,
                storage.take().expect("storage present for write"),
                scalar_type,
                value,
            )?;
            Some(writes)
        } else {
            None
        };
        // Publish the result (and validate any CompareExchangeOnce outcome carrier)
        // before committing staged writes so a malformed result leaves the cell unchanged.
        match (prior, &operation.result) {
            (Some(prior), OperationResult::Structural(result))
                if matches!(event, AtomicAccessEvent::CompareExchangeOnce { .. }) =>
            {
                let custody = event.single_attempt_custody().ok_or(malformed())?;
                if !terminal_psi::types::atomic_once_result_is_plain(result, custody) {
                    return Err(malformed());
                }
                let types = self.structural_types();
                let cases = terminal_psi::types::atomic_once_outcome_cases(
                    types.declaration(&result.structural_type)?,
                    scalar_type,
                    custody,
                )
                .ok_or(malformed())?;
                let index = usize::from(replaced);
                let result_case = cases[index].id;
                let fields = match custody.outcome_identity.cases()[index].payload {
                    None => Vec::new(),
                    Some(payload) => {
                        use language_core::atomic::AtomicCompareExchangeOutcomePayload;
                        let value = match payload {
                            AtomicCompareExchangeOutcomePayload::Observed
                            | AtomicCompareExchangeOutcomePayload::Displaced => prior,
                            AtomicCompareExchangeOutcomePayload::Proposed => {
                                let id = proposed_id.ok_or(malformed())?;
                                self.values
                                    .get(&id)
                                    .cloned()
                                    .filter(|operand| operand.scalar_type() == scalar_type)
                                    .ok_or(TerminalInterpretError::VerifiedValueMissing(id))?
                            }
                        };
                        vec![(
                            vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                cases[index].fields.first().ok_or(malformed())?.id,
                            )],
                            value,
                        )]
                    }
                };
                let mut value = crate::boundary::values::TerminalAggregateValue::from_scalars(
                    result.structural_type,
                    Some(result_case),
                    fields,
                );
                value.set_declared_scalar_storage(
                    self.structural_declaration(result.structural_type)?,
                    |identity| self.structural_types().get(&identity),
                )?;
                self.publish_aggregate(result, value)?;
            }
            (Some(prior), OperationResult::Scalar(result)) if result.scalar_type == scalar_type => {
                if matches!(event, AtomicAccessEvent::CompareExchangeOnce { .. }) {
                    return Err(malformed());
                }
                self.values.insert(result.id, prior)?;
            }
            (None, OperationResult::Unit) => {}
            _ => return Err(malformed()),
        }
        if let Some(writes) = writes.take() {
            writes.commit(self)?;
        }
        Ok(())
    }
}

fn validate_atomic_event_operands<'a>(
    event: AtomicAccessEvent,
    operand_ref: &impl Fn(
        semantic_vocabulary::ValueId,
    ) -> Result<&'a TerminalScalarValue, TerminalInterpretError>,
) -> Result<(), TerminalInterpretError> {
    match event {
        AtomicAccessEvent::Load { .. } => Ok(()),
        AtomicAccessEvent::Store { value, .. }
        | AtomicAccessEvent::Swap { value, .. }
        | AtomicAccessEvent::ReadModifyWrite { operand: value, .. } => {
            let _ = operand_ref(value)?;
            Ok(())
        }
        AtomicAccessEvent::CompareExchange {
            expected,
            replacement,
            ..
        }
        | AtomicAccessEvent::CompareExchangeOnce {
            expected,
            replacement,
            ..
        } => {
            let _ = operand_ref(expected)?;
            let _ = operand_ref(replacement)?;
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::atomic::MemoryOrdering;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};

    #[test]
    fn compare_exchange_validates_replacement_operand_unconditionally() {
        let expected_id = ValueId::new(1).expect("non-zero value id");
        let missing_replacement = ValueId::new(2).expect("non-zero value id");
        let wrong_type_replacement = ValueId::new(3).expect("non-zero value id");
        let valid_replacement = ValueId::new(4).expect("non-zero value id");
        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).expect("u32");
        let u32_value = TerminalScalarValue::Integer {
            scalar_type: u32_type,
            value: IntegerValue::Unsigned(7),
        };
        let bool_value =
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE);
        let lookup = |id: ValueId| match id {
            id if id == expected_id => Ok(&u32_value),
            id if id == valid_replacement => Ok(&u32_value),
            id if id == wrong_type_replacement => {
                if bool_value.scalar_type() == ScalarType::Integer(u32_type) {
                    Ok(&bool_value)
                } else {
                    Err(TerminalInterpretError::VerifiedValueMissing(id))
                }
            }
            other => Err(TerminalInterpretError::VerifiedValueMissing(other)),
        };

        let missing = AtomicAccessEvent::CompareExchange {
            expected: expected_id,
            replacement: missing_replacement,
            success: MemoryOrdering::ReceivePublish,
            failure: MemoryOrdering::Receive,
        };
        assert!(matches!(
            validate_atomic_event_operands(missing, &lookup),
            Err(TerminalInterpretError::VerifiedValueMissing(id)) if id == missing_replacement
        ));

        let wrong_type = AtomicAccessEvent::CompareExchange {
            expected: expected_id,
            replacement: wrong_type_replacement,
            success: MemoryOrdering::ReceivePublish,
            failure: MemoryOrdering::Receive,
        };
        assert!(matches!(
            validate_atomic_event_operands(wrong_type, &lookup),
            Err(TerminalInterpretError::VerifiedValueMissing(id)) if id == wrong_type_replacement
        ));

        let valid = AtomicAccessEvent::CompareExchange {
            expected: expected_id,
            replacement: valid_replacement,
            success: MemoryOrdering::ReceivePublish,
            failure: MemoryOrdering::Receive,
        };
        assert!(validate_atomic_event_operands(valid, &lookup).is_ok());
    }
}
