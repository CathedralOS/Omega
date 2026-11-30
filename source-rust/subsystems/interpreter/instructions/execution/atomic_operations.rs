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
        let machine = self.program.verified_machine(self.current_machine)?;
        let root = self.structural_value(place)?;
        let access = terminal_semantics::arrival_parameter(machine, place)
            .filter(|parameter| parameter.structural_type == root.structural_type)
            .map(|parameter| parameter.access)
            .or_else(|| {
                let (producer, structural_type) = machine.producing_operation(place)?;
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
        let operand = |value| {
            self.values
                .get(&value)
                .cloned()
                .filter(|operand: &TerminalScalarValue| operand.scalar_type() == scalar_type)
                .ok_or(TerminalInterpretError::VerifiedValueMissing(value))
        };
        let prior = if event.observes_resident() {
            let prior = self.read_primitive_storage(
                place,
                storage.clone(),
                scalar_type,
                scalar_type,
                false,
            )?;
            Some(prior)
        } else {
            None
        };
        let replacement = match event {
            AtomicAccessEvent::Load { .. } => None,
            AtomicAccessEvent::Store { value, .. } | AtomicAccessEvent::Swap { value, .. } => {
                Some(operand(value)?)
            }
            AtomicAccessEvent::ReadModifyWrite {
                operation: arithmetic,
                operand: value,
                ..
            } => Some(
                terminal_semantics::atomic_read_modify_write(
                    arithmetic,
                    prior.clone().ok_or(malformed())?,
                    operand(value)?,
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
                let matched = prior.as_ref().ok_or(malformed())? == &operand(expected)?;
                matched.then(|| operand(replacement)).transpose()?
            }
        };
        let proposed = match event {
            AtomicAccessEvent::CompareExchangeOnce { replacement, .. } => {
                Some(operand(replacement)?)
            }
            _ => None,
        };
        let replaced = replacement.is_some();
        let mut writes = PrimitiveStorageWrites::default();
        if let Some(value) = replacement {
            writes.stage(self, place, storage, scalar_type, value)?;
        }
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
                                proposed.ok_or(malformed())?
                            }
                        };
                        vec![(
                            vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                cases[index].fields[0].id,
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
        writes.commit(self)?;
        Ok(())
    }
}
