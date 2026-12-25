// We evaluate compile-time scalar observations demanded by a published Psi
// program against its target inputs and charge work to the caller's meter.
// `evaluate_scope` validates the deployment's address model, calls
// `demand::discover` to transitively collect required layout and entry jobs and
// verify provider/import availability, orders them topologically via
// `demand::execution_order`, attaches requested entry-local captures via
// `demand::retain_entry_results`, and then executes each job in order while
// discharging ready scalar conditions after every step.
//
// Scope boundary: bodyless imports (such as canonical float boundaries) stay
// unavailable during constant evaluation unless the target's owner supplies a
// `TargetImportRealizations` adapter. Unscoped (target-independent) evaluation
// refuses import realizations outright so target-specific behavior cannot leak
// into portable observations.

mod demand;
mod receipts;
mod scopes;

pub use receipts::{
    CanonicalScalarEvaluationReceipt, PURE_PSI_WORK_BUDGET, PureTerminalEvaluationOutcome,
};
pub use scopes::{ScalarApplicationCompletion, ScalarScopeEvaluation, prepare_scalar_applications};

#[cfg(test)]
mod tests;

use build_model::work::EvaluationWorkMeter;
use psi_scalar_applications::{ScalarApplicationObservations, ScalarConditionSelection};
use semantic_vocabulary::ScalarApplicationId;
use terminal_interpreter::{
    TerminalEntryResultRequest, TerminalExecutionResult, TerminalExecutionStatus,
    TerminalInstantiation, TerminalProgram, TerminalScalarApplicationRequest,
};
use terminal_semantics::entry_values::TerminalScalarValue;

/// Uninhabited [`TargetImportRealizations`] / [`AdmittedImportRealizations`]
/// marker used when a scope leaves bodyless imports unrealized (`None`).
pub enum NoImportRealizations {}

impl AdmittedImportRealizations for NoImportRealizations {
    fn realizes(&self, _boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        match *self {}
    }

    fn bind(
        &self,
        _instance: &mut terminal_interpreter::TerminalInstance<'_, '_>,
    ) -> Result<(), String> {
        match *self {}
    }
}

impl TargetImportRealizations for NoImportRealizations {
    type Admitted = Self;

    fn admit(
        &self,
        _imports: &[semantic_vocabulary::BoundaryMachineId],
    ) -> Result<Self::Admitted, String> {
        match *self {}
    }
}

/// Supplies target-specific execution for bodyless imports (such as canonical
/// float boundaries) during Terminal Psi constant evaluation. Any import left
/// unimplemented stays unavailable to constant evaluation.
pub trait TargetImportRealizations: Send + Sync {
    type Admitted: AdmittedImportRealizations;

    /// Returns implementations for the imports an entry needs, omitting
    /// unsupported imports so the evaluator can report them by name.
    fn admit(
        &self,
        imports: &[semantic_vocabulary::BoundaryMachineId],
    ) -> Result<Self::Admitted, String>;
}

/// Implementations approved for one entry's imports.
pub trait AdmittedImportRealizations {
    fn realizes(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool;

    /// Binds every implemented import into the interpreter instance.
    fn bind(
        &self,
        instance: &mut terminal_interpreter::TerminalInstance<'_, '_>,
    ) -> Result<(), String>;
}

pub fn evaluate_scalar_applications<'artifact, 'scope>(
    observations: &mut ScalarApplicationObservations<'artifact>,
    value_scope: impl Into<Option<&'scope str>>,
    requested: &[ScalarApplicationId],
    address_model: Option<&semantic_vocabulary::ScalarAddressModel>,
    meter: &mut EvaluationWorkMeter,
) -> Result<ScalarConditionSelection<'artifact>, String> {
    evaluate_scope(
        observations,
        value_scope.into(),
        requested,
        address_model,
        None::<&NoImportRealizations>,
        |program, job, admission| execute_entry(program, job, admission, meter),
    )
}

fn evaluate_scope<'artifact, R: TargetImportRealizations>(
    observations: &mut ScalarApplicationObservations<'artifact>,
    value_scope: Option<&str>,
    requested: &[ScalarApplicationId],
    address_model: Option<&semantic_vocabulary::ScalarAddressModel>,
    import_realizations: Option<&R>,
    mut execute: impl FnMut(
        &TerminalProgram<'artifact>,
        &demand::Job<'artifact, R::Admitted>,
        &psi_scalar_applications::AdmittedScalarEntry<'_, 'artifact>,
    ) -> Result<EntryObservation, String>,
) -> Result<ScalarConditionSelection<'artifact>, String> {
    observations.require_completed_address_model(address_model)?;
    if address_model.is_some_and(|model| {
        Some(model.target.as_ref()) != observations.target()
            || !model.carrier.is_address()
            || model.semantics_version == 0
    }) {
        return Err("scalar evaluation address model differs from its selected deployment".into());
    }
    if import_realizations.is_some() && observations.target().is_none() {
        return Err("scalar import realizations require an explicit deployment selection".into());
    }
    let program = TerminalProgram::borrow_admitted(observations.artifact())
        .map_err(|error| error.to_string())?;
    let mut conditions = observations.conditions(value_scope, requested)?;
    let mut discovered = demand::discover(
        &program,
        observations,
        requested,
        &mut conditions,
        import_realizations,
    )?;
    let order = demand::execution_order(&discovered)?;
    demand::retain_entry_results(observations, &conditions, &mut discovered)?;
    conditions.discharge_ready(observations)?;

    for position in order {
        let job = &discovered.jobs[position];
        if observations.value(job.application)?.is_some() && !job.additional_results {
            continue;
        }
        if job.additional_results {
            observations.request_additional_entry_results(job.application, &job.results)?;
        }
        match &job.execution {
            demand::Execution::Layout => {
                observations
                    .observe_layout(job.application)
                    .map_err(|error| error.to_string())?;
            }
            demand::Execution::Entry {
                machine,
                prerequisites,
                ..
            } => {
                let admission = prerequisites.admit(observations, address_model)?;
                let observed = execute(&program, job, &admission)?;
                for (result, captured) in observed.captured {
                    observations.record_entry_result(
                        job.application,
                        *machine,
                        result,
                        captured,
                    )?;
                }
                observations.record_value(job.application, observed.value)?;
            }
        }
        conditions.discharge_ready(observations)?;
    }
    Ok(conditions)
}

struct EntryObservation {
    value: TerminalScalarValue, // Primary scalar returned by the entry machine.
    captured: Vec<(semantic_vocabulary::ValueId, TerminalScalarValue)>, // Entry-local values requested by scalar range conditions.
}

fn execute_entry<A: AdmittedImportRealizations>(
    program: &TerminalProgram<'_>,
    job: &demand::Job<'_, A>,
    admission: &psi_scalar_applications::AdmittedScalarEntry<'_, '_>,
    meter: &mut EvaluationWorkMeter,
) -> Result<EntryObservation, String> {
    let demand::Execution::Entry {
        machine,
        installation,
        realized_imports,
        ..
    } = &job.execution
    else {
        return Err("scalar entry execution requires an actual entry job".into());
    };
    let account = meter.payment().invocation().cloned();
    let mut instance = program
        .instantiate(TerminalInstantiation {
            float_evaluation:
                terminal_interpreter::float_result_policy::FloatEvaluation::CompileTime,
            account: account.as_ref(),
            installation: Some(installation),
            entry_results: Some(TerminalEntryResultRequest {
                machine: *machine,
                results: &job.results,
            }),
            scalar_application: Some(TerminalScalarApplicationRequest { admission }),
            ..TerminalInstantiation::default()
        })
        .map_err(|error| format!("scalar evaluation entry: {error:?}"))?;
    if let Some(realized) = realized_imports {
        realized.bind(&mut instance)?;
    }
    let result = instance
        .invoke(meter)
        .map_err(|error| format!("scalar evaluation execution: {error:?}"))?;
    let TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(value)) = result else {
        return Err(format!(
            "scalar evaluation did not return a scalar value: {result:?}"
        ));
    };
    let mut captured = Vec::with_capacity(job.results.len());
    for (result, _) in &job.results {
        let value = instance
            .observed_entry_result(*machine, *result)
            .map_err(|error| format!("scalar evaluation observation: {error:?}"))?;
        captured.push((*result, value));
    }
    Ok(EntryObservation { value, captured })
}

/// Execution record and work usage for one evaluated application (including errors).
pub(crate) struct ScalarExecutionReceipt {
    pub application: ScalarApplicationId,
    pub values: Vec<(ScalarApplicationId, TerminalScalarValue)>, // Dependency observations visible to this entry at invocation.
    pub captures: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )>, // Requested entry-local result captures.
    pub outcome: Result<TerminalScalarValue, Box<str>>,
    pub usage: terminal_work::WorkUsage, // Metered work charged to the entry's isolated per-entry meter.
}

pub(crate) fn evaluate_accounted_scope<'artifact, R: TargetImportRealizations>(
    observations: &mut ScalarApplicationObservations<'artifact>,
    value_scope: Option<&str>,
    requested: &[ScalarApplicationId],
    address_model: Option<&semantic_vocabulary::ScalarAddressModel>,
    import_realizations: Option<&R>,
    sponsor: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ceiling: u64,
) -> (
    Result<ScalarConditionSelection<'artifact>, String>,
    Vec<ScalarExecutionReceipt>,
) {
    let mut records = Vec::new();
    let result = evaluate_scope(
        observations,
        value_scope,
        requested,
        address_model,
        import_realizations,
        |program, job, admission| {
            let mut meter = match sponsor {
                Some(account) => build_model::work::sponsored_meter(account.clone(), Some(ceiling))
                    .map_err(|error| format!("scalar evaluation sponsorship: {error:?}"))?,
                None => build_model::work::unsponsored_meter(Some(ceiling)),
            };
            let values = admission.observations().values().observed().collect();
            let result = execute_entry(program, job, admission, &mut meter);
            records.push(ScalarExecutionReceipt {
                application: job.application,
                values,
                captures: job.results.clone(),
                outcome: result
                    .as_ref()
                    .map(|observed| observed.value.clone())
                    .map_err(|error| Box::from(error.as_str())),
                usage: meter.into_usage(),
            });
            result
        },
    );
    (result, records)
}
