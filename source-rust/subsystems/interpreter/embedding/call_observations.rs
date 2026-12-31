// Direct-call argument observation for compiler evaluations.
//
// During compile-time evaluation, the compiler can register a set of
// `TerminalCallObservation` selectors naming exact `(caller, site, callee, argument)`
// coordinates. Before execution begins, `select_call_observations` validates each
// selector against the callee's parameter order, computes its carrier index
// (scalar vs. structural), and sorts the selectors by call coordinate. Whenever
// `observe_direct_call` executes a matching direct call, we binary-search the
// sorted selector range and append the observed integer or active sum-case
// payload to `records` in execution order, holding an `EvaluationStorageLease`
// per capture until `finish` transfers the total into result custody on normal
// completion.
//
// Runtime and component executions install no observer. Only direct calls with
// integer scalar arguments or owned, plain, local scalar-case structural
// arguments are accepted; resident storage, borrowed views, and opaque carriers
// are refused, and failed or crashed invocations drop all captured observations
// along with their leases.
//
// Unit tests live in `call_observations/tests.rs`.

use crate::TerminalBoundaryStorageValue;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::scalar_contents;
use crate::engine::execution::TerminalExecution;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, InvocationSite, MachineId, OperationId, ScalarType,
};
use terminal_psi::{BoundaryParameterKind, DirectCallParts, StructuralAccess};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct TerminalCallObservation {
    pub caller: MachineId,
    pub site: InvocationSite,
    pub callee: MachineId,
    /// Zero-based source parameter position, including scalar and structural formals.
    pub argument: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub struct ObservedTerminalCall {
    pub call: TerminalCallObservation,
    pub values: Vec<TerminalBoundaryStorageValue>,
}

pub(crate) struct CallObservations {
    selectors: Vec<SelectedArgument>, // Sorted by `call` so one call site maps to a contiguous range.
    pub(crate) records: Vec<ObservedTerminalCall>, // Appended in actual execution order, not selector order.
    // Each recorded value owns storage until it becomes part of a successful
    // result. A failed invocation drops the observations with their leases.
    leases: Vec<EvaluationStorageLease>,
    cells: u64,                // Total cells accumulated across `records` for `finish`.
    bytes: u64,                // Total bytes accumulated across `records` for `finish`.
    pub(crate) complete: bool, // True only after `finish` charges result custody on normal return.
    _selector_storage: EvaluationStorageLease,
}

#[derive(Clone, Copy)]
struct SelectedArgument {
    call: TerminalCallObservation,
    kind: BoundaryParameterKind,
    carrier_index: usize, // Position within the callee's scalar-only or structural-only argument list.
}

fn unsupported() -> TerminalInterpretError {
    TerminalInterpretError::UnsupportedSemanticVariant(
        "compiler call observation requires a direct call with a numeric or owned plain scalar-case argument",
    )
}

impl CallObservations {
    pub(crate) fn finish(
        &mut self,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(), TerminalInterpretError> {
        if !self.complete {
            account
                .ok_or_else(unsupported)?
                .charge_result_custody(self.cells, self.bytes)
                .map_err(TerminalInterpretError::Storage)?;
            self.leases.clear();
            self.complete = true;
        }
        Ok(())
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn select_call_observations(
        &mut self,
        calls: &[TerminalCallObservation],
    ) -> Result<(), TerminalInterpretError> {
        if self.call_observations.is_some() {
            return Err(unsupported());
        }
        if calls.is_empty() {
            return Ok(());
        }
        let account = self.account.as_ref().ok_or_else(unsupported)?;
        let count = u64::try_from(calls.len()).map_err(|_| malformed())?;
        let bytes = count
            .checked_mul(size_of::<SelectedArgument>() as u64)
            .ok_or_else(malformed)?;
        let storage = account
            .reserve_storage(count, bytes)
            .map_err(TerminalInterpretError::Storage)?;
        let mut selectors = Vec::with_capacity(calls.len());
        for selector in calls {
            let InvocationSite::Operation(id) = selector.site else {
                return Err(unsupported());
            };
            let caller_body = self
                .program
                .machine_body(selector.caller)
                .ok_or_else(unsupported)?;
            let operation = caller_body.operation_by_id(id).ok_or_else(unsupported)?;
            let call = terminal_psi::direct_call_parts(&operation.kind)
                .filter(|call| call.callee == selector.callee)
                .ok_or_else(unsupported)?;
            let callee = self.program.verified_machine(call.callee)?;
            let position = selector.argument as usize;
            let kind = *callee
                .parameter_order
                .get(position)
                .ok_or_else(unsupported)?;
            let carrier_index = callee.parameter_order[..position]
                .iter()
                .filter(|prior| **prior == kind)
                .count();
            selectors.push(SelectedArgument {
                call: *selector,
                kind,
                carrier_index,
            });
        }
        if selectors.len() > 1 && !selectors.is_sorted_by_key(|entry| entry.call) {
            selectors.sort_unstable_by_key(|entry| entry.call);
        }
        if selectors
            .windows(2)
            .any(|pair| pair[0].call == pair[1].call)
        {
            return Err(unsupported());
        }
        self.call_observations = Some(Box::new(CallObservations {
            selectors,
            records: Vec::new(),
            leases: Vec::new(),
            cells: 0,
            bytes: 0,
            complete: false,
            _selector_storage: storage,
        }));
        Ok(())
    }

    pub(crate) fn observe_direct_call(
        &mut self,
        operation: OperationId,
        call: DirectCallParts<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let site = InvocationSite::Operation(operation);
        let key = (self.current_machine, site, call.callee);
        let observations = self.call_observations.as_ref().ok_or_else(malformed)?;
        let selectors = &observations.selectors;
        let Some(first) = selectors.first() else {
            return Ok(());
        };
        let first_key = (first.call.caller, first.call.site, first.call.callee);
        if key < first_key {
            return Ok(());
        }
        let last_index = selectors.len() - 1;
        let last = &selectors[last_index];
        let last_key = (last.call.caller, last.call.site, last.call.callee);
        if key > last_key {
            return Ok(());
        }
        let mut index = if key == first_key {
            0
        } else if last_index <= 1 {
            1
        } else {
            1 + selectors[1..last_index].partition_point(|entry| {
                (entry.call.caller, entry.call.site, entry.call.callee) < key
            })
        };
        while let Some(selector) = self
            .call_observations
            .as_ref()
            .and_then(|state| state.selectors.get(index))
            .copied()
        {
            if (
                selector.call.caller,
                selector.call.site,
                selector.call.callee,
            ) != key
            {
                break;
            }
            self.capture_call_argument(selector, call)?;
            index += 1;
        }
        Ok(())
    }

    fn capture_call_argument(
        &mut self,
        selector: SelectedArgument,
        call: DirectCallParts<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let callee = self.program.verified_machine(call.callee)?;
        let index = selector.carrier_index;
        enum ArgumentValue {
            Integer(crate::TerminalScalarValue),
            Case(crate::TerminalScalarCaseResult),
        }
        let observed = match selector.kind {
            BoundaryParameterKind::Scalar => {
                let scalar =
                    self.scalar_value(*call.arguments.get(index).ok_or_else(unsupported)?)?;
                if !matches!(scalar.scalar_type(), ScalarType::Integer(_)) {
                    return Err(unsupported());
                }
                ArgumentValue::Integer(scalar)
            }
            BoundaryParameterKind::Structural => {
                let argument = call
                    .structural_arguments
                    .get(index)
                    .ok_or_else(unsupported)?;
                let formal = callee
                    .structural_parameters
                    .get(index)
                    .ok_or_else(unsupported)?;
                if argument.access != StructuralAccess::Owned
                    || formal.access != StructuralAccess::Owned
                    || !argument.path.is_empty()
                    || self
                        .program
                        .catalogs
                        .types
                        .opaque_representations
                        .iter()
                        .any(|entry| {
                            entry.opaque == formal.structural_type
                                || entry.carrier == formal.structural_type
                        })
                {
                    return Err(unsupported());
                }
                let value =
                    self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
                if value.structural_type != formal.structural_type {
                    return Err(unsupported());
                }
                let snapshot = self
                    .snapshot_scalar_case(&value, |cell| match cell {
                        crate::storage::scalar_storage::ScalarCell::Local(value) => {
                            Ok(value.clone())
                        }
                        crate::storage::scalar_storage::ScalarCell::Resident { .. } => {
                            Err(unsupported())
                        }
                    })?
                    .ok_or_else(unsupported)?;
                if snapshot.value().fields.iter().any(|field| {
                    !matches!(
                        field.contents,
                        crate::TerminalStorageContents::Scalar {
                            stored_scalar: ScalarType::Integer(_),
                            ..
                        }
                    )
                }) {
                    return Err(unsupported());
                }
                ArgumentValue::Case(snapshot)
            }
        };
        let fields = match &observed {
            ArgumentValue::Integer(_) => 0,
            ArgumentValue::Case(case) => case.value().fields.len(),
        };
        let cells = u64::try_from(fields)
            .ok()
            .and_then(|count_value| count_value.checked_add(2))
            .ok_or_else(malformed)?;
        let bytes = (size_of::<ObservedTerminalCall>() + size_of::<EvaluationStorageLease>())
            .checked_add(size_of::<TerminalBoundaryStorageValue>())
            .and_then(|count_value| {
                fields
                    .checked_mul(
                        size_of::<TerminalBoundaryStorageValue>()
                            + 2 * size_of::<CanonicalStructuralPathSegment>(),
                    )
                    .and_then(|fields| count_value.checked_add(fields))
            })
            .and_then(|count_value| u64::try_from(count_value).ok())
            .ok_or_else(malformed)?;
        let account = self.account.as_ref().ok_or_else(unsupported)?;
        // The meter already charged the executed call. Retaining its arguments
        // consumes storage and result custody under the same invocation.
        let lease = account
            .reserve_storage(cells, bytes)
            .map_err(TerminalInterpretError::Storage)?;
        let values = match observed {
            ArgumentValue::Case(snapshot) => snapshot.value().canonical_contents(),
            ArgumentValue::Integer(scalar) => vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: scalar_contents(scalar),
            }],
        };
        let observations = self.call_observations.as_mut().ok_or_else(malformed)?;
        observations.cells = observations
            .cells
            .checked_add(cells)
            .ok_or_else(malformed)?;
        observations.bytes = observations
            .bytes
            .checked_add(bytes)
            .ok_or_else(malformed)?;
        observations.records.push(ObservedTerminalCall {
            call: selector.call,
            values,
        });
        observations.leases.push(lease);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
