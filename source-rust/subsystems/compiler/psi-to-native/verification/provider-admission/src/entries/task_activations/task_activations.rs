//! Check published task demands against the selected provider, target storage
//! and suspension policy when binding the native execution scope.

mod arguments;
mod carry;
mod provider;
mod stack;
mod storage;

use diagnostics::Diagnostic;
use terminal_psi::{TerminalIdentityIndex, TerminalIdentityTable, TerminalTaskActivationDemand};
use wire::fnv1a::Fnv1a;

use arguments::TaskArgumentLayout;
pub use stack::{
    ActivationDemandReport, ResidentExecutionChain, validate_shared_execution_capacity,
};
use stack::{compose_task_stack_demand, project_wcsu_stack_plan};
use storage::TaskStorage;

pub fn validate_task_activations(
    artifact: terminal_codec::TerminalArtifactView<'_>,
    scope: &target_bound_program::NativeExecutionScope,
    providers: &build_providers::selections::SelectedProviderPlanFacts,
    profile: target::TargetProfile,
) -> Result<(), Vec<Diagnostic>> {
    let module = artifact.module();
    let demands = &module.execution.task_activation_demands;
    if demands.is_empty() {
        return Ok(());
    }
    let reach = scope.reach();
    if reach.layouts().target() != profile.target_name() {
        return Err(vec![
            Diagnostic::error("task storage was admitted for a different target")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]);
    }
    let geometry = reach.layouts().geometry(artifact).map_err(|error| {
        vec![
            Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]
    })?;
    let witnesses = module.execution.packages.abstract_witnesses();
    let storage = TaskStorage::new(
        geometry.declarations(),
        calling_conventions::terminal_layout::StorageLayoutInputs {
            owned_sequences: reach.owned_sequence_bounds(),
            package_witnesses: &witnesses,
            execution_owners: reach.execution_owners(),
            ..Default::default()
        },
        profile,
    )?;
    for demand in demands {
        let prepared = match demand.origin {
            terminal_psi::TerminalActivationOrigin::Caller(entry) => {
                if !reach.contains_boundary(entry.preparation) {
                    continue;
                }
                scope
                    .prepared_worker(entry.preparation)
                    .map(|worker| worker.shape().selected)
            }
            terminal_psi::TerminalActivationOrigin::TaskRuntime(_) => None,
        };
        let report = check_plan(
            demand,
            &module.identities,
            providers,
            profile,
            &storage,
            prepared,
        )?;
        if report.storage == terminal_psi::TerminalActivationStorage::Split
            && matches!(
                demand.origin,
                terminal_psi::TerminalActivationOrigin::TaskRuntime(_)
            )
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "activation storage plan Split has no TaskRuntime realization on target `{}`; Fixed is never substituted",
                    profile.target_name()
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
    }
    Ok(())
}

fn check_plan(
    demand: &TerminalTaskActivationDemand,
    identities: &TerminalIdentityTable,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    profile: target::TargetProfile,
    storage: &TaskStorage<'_>,
    prepared: Option<terminal_psi::TerminalPreparedActivationEntry>,
) -> Result<ActivationDemandReport, Vec<Diagnostic>> {
    let target = profile.native_target();
    let selected_storage = demand.storage();
    match &demand.origin {
        terminal_psi::TerminalActivationOrigin::TaskRuntime(runtime) => {
            identity_text(identities, runtime.requirement_callable_identity)?;
            provider::validate_selected_runtime(identities, selected_provider_plans, runtime)?;
        }
        terminal_psi::TerminalActivationOrigin::Caller(entry) => {
            if Some(*entry) != prepared {
                return Err(vec![
                    Diagnostic::error(
                        "caller-funded activation demand differs from its reached preparation",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]);
            }
        }
    }
    let shapes = demand
        .signature_arguments
        .iter()
        .map(|argument| storage.value(argument.value_type))
        .collect::<Result<Vec<_>, _>>()?;
    for argument in &demand.signature_arguments {
        identity_text(identities, argument.normalized_identity)?;
    }
    let argument_layout = TaskArgumentLayout::new(shapes.into_iter()).map_err(plan_diagnostic)?;
    storage.value(demand.signature_outcome.value_type)?;
    identity_text(identities, demand.signature_outcome.normalized_identity)?;
    let frames = demand
        .frames
        .iter()
        .map(|frame| storage.frame(frame, identities))
        .collect::<Result<Vec<_>, _>>()?;
    let stack_demand = compose_task_stack_demand(
        nonzero(demand.root_frame, "task-stack-frame")?,
        selected_storage,
        storage.control_header(),
        frames,
    )
    .map_err(plan_diagnostic)?;
    let mut representation = Fnv1a::new();
    representation.byte(0x53);
    representation.string_terminated(match selected_storage {
        terminal_psi::TerminalActivationStorage::Fixed => "fixed-nonmoving-stack-v1",
        terminal_psi::TerminalActivationStorage::Split => "split-conservative-frame-v1",
    });
    representation.bytes(&target.wire_identity_bytes());
    let projection = project_wcsu_stack_plan(&stack_demand, representation.finish_or(1));
    carry::validate_crossing_identities(&demand.crossings).map_err(plan_diagnostic)?;
    nonzero(demand.contract_report_fingerprint, "machine-contract")?;
    nonzero(demand.entry_report_fingerprint, "machine-entry")?;
    carry::validate_crossings(demand).map_err(plan_diagnostic)?;
    if !argument_layout.is_canonical().map_err(plan_diagnostic)? {
        return Err(plan_diagnostic(TaskPlanDiagnostic(
            "activation argument layout is not the canonical packed marshalling layout".into(),
        )));
    }
    projection
        .validate(stack_demand.bytes, stack_demand.alignment)
        .map_err(plan_diagnostic)?;
    for identity in [demand.machine_callable_identity, demand.entry] {
        identity_text(identities, identity)?;
    }
    Ok(stack_demand.report)
}

fn identity_text(
    identities: &TerminalIdentityTable,
    identity: TerminalIdentityIndex,
) -> Result<&str, Vec<Diagnostic>> {
    identities.text(identity).ok_or_else(|| {
        vec![
            Diagnostic::error("task demand has an unresolved identity")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]
    })
}

fn nonzero(value: u64, subject: &str) -> Result<u64, Vec<Diagnostic>> {
    if value == 0 {
        return Err(vec![
            Diagnostic::error(format!("normalized {subject} identity cannot be zero"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]);
    }
    Ok(value)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct TaskPlanDiagnostic(String);

impl std::fmt::Display for TaskPlanDiagnostic {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for TaskPlanDiagnostic {}

fn validate_alignment(alignment: u64, subject: &str) -> Result<(), TaskPlanDiagnostic> {
    if !alignment.is_power_of_two() {
        return Err(TaskPlanDiagnostic(format!(
            "{subject} alignment {alignment} is not a nonzero power of two"
        )));
    }
    Ok(())
}

fn plan_diagnostic(error: TaskPlanDiagnostic) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(error.to_string())
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
    ]
}

#[cfg(test)]
mod tests;
