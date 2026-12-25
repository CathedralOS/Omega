// Validates that a `TaskRuntime` activation demand binds uniquely to one
// retained selected provider plan, one requirement method, and one covering row.

use super::{identity_text, nonzero};
use build_providers::plans::{ServiceMethod, ServiceSchema};
use diagnostics::Diagnostic;
use terminal_psi::{
    TerminalIdentityTable, TerminalTaskRuntimeSelection, TerminalTaskStartOperation,
};

pub(super) fn validate_selected_runtime(
    identities: &TerminalIdentityTable,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    demand: &TerminalTaskRuntimeSelection,
) -> Result<(), Vec<Diagnostic>> {
    let requirement_owner_package = demand.requirement_owner_package;
    let requirement_owner_path = identity_text(identities, demand.requirement_owner_path)?;
    let authored_requirement_identity =
        identity_text(identities, demand.authored_requirement_identity)?;
    let binds_authored_requirement = |schema: &ServiceSchema, method: &ServiceMethod| {
        &*method.requirement_owner == requirement_owner_path
            && method.requirement_owner_package_identity == requirement_owner_package
            && schema.identity_text(method.requirement_identity) == authored_requirement_identity
    };
    if !demand.requirement_in_scope {
        return Err(vec![
            Diagnostic::error("TaskRuntime boundary slot has no retained selected provider plan")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]);
    }
    let mut matched_plan = None;
    let mut matched_plan_count = 0usize;
    let mut matched_method = None;
    let mut matched_method_count = 0usize;
    for plan in selected_provider_plans.plans() {
        if plan
            .schema
            .identity_text(plan.schema.declaration.trait_name)
            != requirement_owner_path
            || plan.schema.declaration.trait_package_identity != requirement_owner_package
        {
            continue;
        }
        let mut plan_method = None;
        let mut plan_method_count = 0usize;
        for method in &plan.schema.declaration.methods {
            if binds_authored_requirement(&plan.schema, method) {
                if plan_method.is_none() {
                    plan_method = Some(method);
                }
                plan_method_count += 1;
            }
        }
        if plan_method_count > 0 {
            if matched_plan.is_none() {
                matched_plan = Some(plan);
                matched_method = plan_method;
                matched_method_count = plan_method_count;
            }
            matched_plan_count += 1;
        }
    }
    let plan = match (matched_plan, matched_plan_count) {
        (Some(plan), 1) => plan,
        (_, 0) => {
            return Err(vec![
                Diagnostic::error(
                    "TaskRuntime boundary slot has no retained selected provider plan",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        (_, count) => {
            return Err(vec![
                Diagnostic::error(format!(
                    "TaskRuntime boundary slot matches {count} retained selected provider plans"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
    };
    let requirement_name = match demand.operation {
        TerminalTaskStartOperation::Start => "start",
        TerminalTaskStartOperation::TryStart => "try_start",
    };
    let method = match (matched_method, matched_method_count) {
        (Some(method), 1) => method,
        (_, 0) => {
            return Err(vec![
                Diagnostic::error(format!(
                    "selected TaskRuntime provider plan `{}` has no `{requirement_name}` requirement",
                    plan.name
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        (_, count) => {
            return Err(vec![
                Diagnostic::error(format!(
                    "selected TaskRuntime provider plan `{}` has {count} `{requirement_name}` requirements; operation binding must be exact",
                    plan.name
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
    };
    let covering_rows = plan
        .rows
        .iter()
        .filter(|row| plan.schema.row_binds_method(row, method, &plan.identities))
        .count();
    if covering_rows != 1 {
        return Err(vec![Diagnostic::error(format!(
            "selected TaskRuntime provider plan `{}` binds `{requirement_name}` {covering_rows} times; exactly one operation realization is required",
            plan.name
        )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
    }
    nonzero(plan.report_fingerprint(), "task-runtime")?;
    Ok(())
}
