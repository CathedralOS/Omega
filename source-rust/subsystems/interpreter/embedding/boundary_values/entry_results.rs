// Entry-result observation and scalar-entry check capture for root activations.

use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::{MachineId, ScalarType, ValueId};

#[derive(Clone, Copy)]
pub struct TerminalEntryResultRequest<'request> {
    pub machine: MachineId, // Must match the root activation's entry machine.
    pub results: &'request [(ValueId, ScalarType)], // Unique root-machine scalar results to capture once.
}

pub(crate) struct EntryResults {
    machine: MachineId, // Root machine being observed; recursive activations are ignored.
    rows: RuntimeRows<ValueId, (ScalarType, Option<TerminalScalarValue>)>, // Expected carrier and single captured value per requested ValueId.
}

// Fast-path boundary checks and a direct offset probe for dense sequential ValueIds
// before falling back to binary search on the interior slice.
fn lookup_expected_entry_result(
    expected: &[(ValueId, ScalarType, bool)],
    target: ValueId,
) -> Option<usize> {
    let first = expected.first()?;
    if target < first.0 {
        return None;
    }
    if target == first.0 {
        return Some(0);
    }
    let last_index = expected.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &expected[last_index];
    if target > last.0 {
        return None;
    }
    if target == last.0 {
        return Some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    if let Ok(offset) = usize::try_from(target.get() - first.0.get())
        && let Some(candidate) = expected.get(offset)
        && candidate.0 == target
    {
        return Some(offset);
    }
    expected[1..last_index]
        .binary_search_by_key(&target, |(value, _, _)| *value)
        .ok()
        .map(|offset| offset + 1)
}

fn failure(reason: &'static str) -> TerminalInterpretError {
    TerminalInterpretError::EntryResultObservation(reason)
}

impl EntryResults {
    fn captured_value(
        &self,
        result: ValueId,
        scalar_type: ScalarType,
    ) -> Result<Option<TerminalScalarValue>, String> {
        let (expected, value) = self
            .rows
            .get(&result)
            .ok_or("scalar entry check names an unrequested result occurrence")?;
        if *expected != scalar_type {
            return Err(
                "internal compiler error: scalar entry check changed its result type".into(),
            );
        }
        Ok(value.clone())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn request_scalar_entry_checks(
        &mut self,
        checks: psi_scalar_applications::ScalarEntryChecks,
        explicit: Option<TerminalEntryResultRequest<'_>>,
    ) -> Result<(), TerminalInterpretError> {
        if self.scalar_entry_checks.is_some() {
            return Err(failure("scalar entry checks were already installed"));
        }
        if explicit.is_some_and(|request| request.machine != self.current_machine) {
            return Err(failure(
                "entry result observations name a different root activation",
            ));
        }
        let explicit_results = explicit.map(|request| request.results).unwrap_or(&[]);
        let mut results = Vec::with_capacity(explicit_results.len() + checks.results().len());
        results.extend_from_slice(explicit_results);
        let mut requested_carriers = crate::SortedIdMap::new();
        for &(result, scalar_type) in explicit_results {
            requested_carriers.or_insert(result, scalar_type);
        }
        for &(result, scalar_type) in checks.results() {
            if let Some(&existing) = requested_carriers.get(&result) {
                if existing != scalar_type {
                    return Err(failure(
                        "scalar entry check and explicit observation disagree on the result carrier",
                    ));
                }
            } else {
                requested_carriers.insert(result, scalar_type);
                results.push((result, scalar_type));
            }
        }
        self.request_entry_results(TerminalEntryResultRequest {
            machine: self.current_machine,
            results: &results,
        })?;
        self.scalar_entry_checks = Some(checks);
        Ok(())
    }

    pub(crate) fn request_entry_results(
        &mut self,
        request: TerminalEntryResultRequest<'_>,
    ) -> Result<(), TerminalInterpretError> {
        if !self.entry_storage_open || self.entry_results.is_some() {
            return Err(failure(
                "entry result observations must be fixed before execution",
            ));
        }
        if request.machine != self.current_machine || !self.call_stack.is_empty() {
            return Err(failure(
                "entry result observations name a different root activation",
            ));
        }
        let _ = self.program.verified_machine(request.machine)?;
        let mut rows = RuntimeRows::new(self.account.as_ref());
        if !request.results.is_empty() {
            let mut expected_by_value: Vec<(ValueId, ScalarType, bool)> =
                Vec::with_capacity(request.results.len());
            for &(result, scalar_type) in request.results {
                expected_by_value.push((result, scalar_type, false));
            }
            if !expected_by_value
                .windows(2)
                .all(|pair| pair[0].0 < pair[1].0)
            {
                if !expected_by_value.is_sorted_by_key(|(value, _, _)| *value) {
                    expected_by_value.sort_unstable_by_key(|(value, _, _)| *value);
                }
                if expected_by_value
                    .windows(2)
                    .any(|pair| pair[0].0 == pair[1].0)
                {
                    return Err(failure("entry result observation request repeats a result"));
                }
            }
            let body = self
                .program
                .machine_body(request.machine)
                .ok_or_else(|| failure("entry result observation lacks its exact machine body"))?;
            let mut remaining = expected_by_value.len();
            body.for_each_scalar_result(|declaration| {
                if let Some(entry_index) =
                    lookup_expected_entry_result(&expected_by_value, declaration.id)
                {
                    let entry = &mut expected_by_value[entry_index];
                    if !entry.2 && entry.1 == declaration.scalar_type {
                        entry.2 = true;
                        remaining -= 1;
                        if remaining == 0 {
                            return std::ops::ControlFlow::Break(());
                        }
                    }
                }
                std::ops::ControlFlow::Continue(())
            });
            if remaining != 0 {
                return Err(failure(
                    "entry result observation lacks its exact operation and carrier",
                ));
            }
            for &(result, scalar_type, _) in &expected_by_value {
                rows.insert_vacant(result, (scalar_type, None))?;
            }
        }
        self.entry_results = Some(EntryResults {
            machine: request.machine,
            rows,
        });
        Ok(())
    }

    // Only the root activation (empty call stack) may satisfy an entry-result
    // observation; recursive calls into the same machine must not capture or
    // collide with the root's single-assignment slot.
    pub(crate) fn observe_completed_entry_result(
        &mut self,
        result: ValueId,
    ) -> Result<(), TerminalInterpretError> {
        if !self.call_stack.is_empty() {
            return Ok(());
        }
        let Some(observations) = &mut self.entry_results else {
            return Ok(());
        };
        if self.current_machine != observations.machine {
            return Ok(());
        }
        let Some((expected, observed)) = observations.rows.get_mut(&result) else {
            return Ok(());
        };
        if observed.is_some() {
            return Err(failure("entry result occurrence completed more than once"));
        }
        let value = self
            .values
            .get(&result)
            .cloned()
            .ok_or_else(|| failure("completed entry result has no scalar value"))?;
        if value.scalar_type() != *expected {
            return Err(failure(
                "completed entry result changed its declared carrier",
            ));
        }
        *observed = Some(value);
        self.discharge_scalar_entry_checks()
    }

    fn discharge_scalar_entry_checks(&mut self) -> Result<(), TerminalInterpretError> {
        let Some(checks) = &mut self.scalar_entry_checks else {
            return Ok(());
        };
        let observations = self.entry_results.as_ref().ok_or_else(|| {
            failure("scalar entry checks lost their required result observations")
        })?;
        checks
            .discharge_ready(|result, scalar_type| observations.captured_value(result, scalar_type))
            .map_err(|reason| TerminalInterpretError::ScalarApplicationEvaluation(reason.into()))
    }

    pub(crate) fn require_scalar_entry_checks_complete(
        &self,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(checks) = &self.scalar_entry_checks {
            checks.require_complete().map_err(|reason| {
                TerminalInterpretError::ScalarApplicationEvaluation(reason.into())
            })?;
        }
        Ok(())
    }

    pub(crate) fn require_entry_results_complete(&self) -> Result<(), TerminalInterpretError> {
        if self.entry_results.as_ref().is_some_and(|observations| {
            observations.rows.values().any(|(_, value)| value.is_none())
        }) {
            return Err(failure(
                "entry returned without completing every requested result occurrence",
            ));
        }
        Ok(())
    }

    pub(crate) fn observed_entry_result(
        &self,
        machine: MachineId,
        result: ValueId,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if self.result.is_none() || self.failure.is_some() {
            return Err(failure(
                "entry result observations require successful normal completion",
            ));
        }
        let observations = self
            .entry_results
            .as_ref()
            .filter(|observations| observations.machine == machine)
            .ok_or_else(|| failure("entry result observation names an unrequested activation"))?;
        observations
            .rows
            .get(&result)
            .and_then(|(_, value)| value.clone())
            .ok_or_else(|| failure("entry result occurrence was not requested or not completed"))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::SuspendedCallResult;
    use crate::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
    use crate::{TerminalExecutionResult, TerminalExecutionStatus};
    use semantic_vocabulary::{EdgeId, IntegerSign, IntegerType, OperationId};
    use terminal_psi::{
        Operation, OperationKind, OperationResult, TerminalMachineResult, Terminator,
        ValueDeclaration,
    };
    use terminal_work::WorkMeter;

    struct NoEffects;
    impl TerminalEffectHandler for NoEffects {
        fn handle_effect(
            &mut self,
            _: &TerminalEffect,
            memory: crate::TerminalEffectMemory<'_>,
        ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
            memory.require_empty()?;
            Err(TerminalEffectRejection::new("unexpected effect"))
        }
    }

    fn execution() -> TerminalExecution<'static> {
        let mut program = empty_program();
        let program_mut = std::sync::Arc::get_mut(&mut program).unwrap();
        program_mut.fixture_module_mut().machines[0].result =
            TerminalMachineResult::Scalar(ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: Default::default(),
                secrecy: Default::default(),
            });
        program_mut.fixture_module_mut().machines[0].blocks[0].terminator = returned();
        program_mut.fixture_module_mut().machines[0].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                }),
                OperationKind::BooleanConstant { value: true },
            ));
        TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap()
    }

    fn request(execution: &mut TerminalExecution<'_>) {
        execution
            .request_entry_results(TerminalEntryResultRequest {
                machine: MachineId::new(1).unwrap(),
                results: &[(
                    ValueId::new(1).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )],
            })
            .unwrap();
    }

    #[test]
    fn entry_results_capture_successful_operation_once_across_work_pauses() {
        let mut execution = execution();
        request(&mut execution);
        let machine = execution.current_machine;
        let result = ValueId::new(1).unwrap();
        let mut meter = WorkMeter::with_budget(0);
        assert!(matches!(
            execution.resume(&mut meter, &mut NoEffects).unwrap(),
            TerminalExecutionStatus::SponsorExhausted(_)
        ));
        assert!(execution.observed_entry_result(machine, result).is_err());
        meter.replenish(1).unwrap();
        assert!(matches!(
            execution.resume(&mut meter, &mut NoEffects).unwrap(),
            TerminalExecutionStatus::SponsorExhausted(_)
        ));
        assert!(
            execution.observed_entry_result(machine, result).is_err(),
            "captured does not mean completed"
        );
        meter.replenish(1).unwrap();
        assert!(matches!(
            execution.resume(&mut meter, &mut NoEffects).unwrap(),
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
                TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
            ))
        ));
        assert_eq!(
            execution.observed_entry_result(machine, result).unwrap(),
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
        );
        execution
            .values
            .insert(
                result,
                TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
            )
            .unwrap();
        assert_eq!(
            execution.observed_entry_result(machine, result).unwrap(),
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
        );
    }

    #[test]
    fn entry_results_ignore_recursive_activation_and_capture_restored_caller() {
        let mut execution = execution();
        request(&mut execution);
        let result = ValueId::new(1).unwrap();
        execution
            .suspend_with(SuspendedCallResult::Scalar(result), Vec::new())
            .unwrap();
        execution
            .values
            .insert(
                result,
                TerminalScalarValue::BooleanBits(false, semantic_vocabulary::BooleanWidth::BYTE),
            )
            .unwrap();
        execution.observe_completed_entry_result(result).unwrap();
        assert!(execution.require_entry_results_complete().is_err());
        execution
            .values
            .insert(
                result,
                TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
            )
            .unwrap();
        assert!(
            execution
                .settle_return(&returned(), &mut WorkMeter::unbounded())
                .is_ok()
        );
        execution.require_entry_results_complete().unwrap();
        assert!(
            execution
                .settle_return(&returned(), &mut WorkMeter::unbounded())
                .is_ok()
        );
        assert_eq!(
            execution
                .observed_entry_result(MachineId::new(1).unwrap(), result)
                .unwrap(),
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
        );
    }

    #[test]
    fn entry_results_repeated_completion_is_a_sticky_execution_failure() {
        let mut execution = execution();
        request(&mut execution);
        let mut meter = WorkMeter::with_budget(1);
        execution.resume(&mut meter, &mut NoEffects).unwrap();
        execution.next_operation = 0;
        meter.replenish(1).unwrap();
        let failure = execution.resume(&mut meter, &mut NoEffects).unwrap_err();
        assert!(format!("{failure:?}").contains("completed more than once"));
        assert!(execution.failure.is_some());
        assert!(
            execution
                .resume(&mut WorkMeter::unbounded(), &mut NoEffects)
                .is_err()
        );
        assert!(
            execution
                .observed_entry_result(MachineId::new(1).unwrap(), ValueId::new(1).unwrap())
                .is_err()
        );
    }

    #[test]
    fn entry_results_missing_occurrence_cannot_use_final_return() {
        let mut execution = execution();
        request(&mut execution);
        execution.next_operation = 1;
        execution
            .values
            .insert(
                ValueId::new(1).unwrap(),
                TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
            )
            .unwrap();
        let failure = execution
            .resume(&mut WorkMeter::unbounded(), &mut NoEffects)
            .unwrap_err();
        assert!(format!("{failure:?}").contains("without completing"));
        assert!(execution.result.is_none());
    }

    #[test]
    fn entry_results_require_exact_root_operation_carrier_and_unique_request() {
        for (machine, results) in [
            (
                MachineId::new(2).unwrap(),
                vec![(
                    ValueId::new(1).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )],
            ),
            (
                MachineId::new(1).unwrap(),
                vec![(
                    ValueId::new(2).unwrap(),
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )],
            ),
            (
                MachineId::new(1).unwrap(),
                vec![(
                    ValueId::new(1).unwrap(),
                    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
                )],
            ),
            (
                MachineId::new(1).unwrap(),
                vec![
                    (
                        ValueId::new(1).unwrap(),
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    );
                    2
                ],
            ),
        ] {
            let mut execution = execution();
            assert!(
                execution
                    .request_entry_results(TerminalEntryResultRequest {
                        machine,
                        results: &results
                    })
                    .is_err()
            );
            assert!(
                execution.entry_results.is_none(),
                "failed request leaves no partial roster"
            );
        }
    }

    fn returned() -> Terminator {
        Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        }
    }
}
