//! Evaluate demanded source values. Layouts, access plans and constants select
//! observations and operands. Nested invocations use the same typed caller,
//! checking path and interpreter, then return their value to the waiting stage.
pub(crate) use crate::compile_product::source_targets::FixedLayoutTargetScope;
pub(crate) use build_model::values::BuildTimeValue;
pub use source_completion_accounting::{PureEvaluationRecord, SourceCompletionAccounting};
pub(crate) use source_completion_accounting::{
    PureTerminalEvaluationOutcome, PureTerminalEvaluationReceipt,
};
pub use source_symbol_table::source_inputs::InvocationSourceConsent;
mod demand_order;
mod demanded_values;
pub(crate) use demanded_values::{ConstantProviderInputs, EvaluatedValues, ValueDemand};
#[path = "domain_access_plans/domain_access_plans.rs"]
mod domain_access_plans;
#[path = "fixed_layouts/fixed_layouts.rs"]
mod fixed_layouts;
mod frontier;
pub(crate) use frontier::PreCheckEvaluation;

mod demands;
pub(crate) use demands::{demanded_declarations, from_supplied_roots};

#[path = "constants/constants.rs"]
mod constants;
pub(crate) use constants::validate_constant_evaluations;

#[path = "calls/calls.rs"]
mod calls;
mod typed_invocation;
pub(crate) use calls::{
    InvocationTarget, PlannedCall, PreparedBuildMachineEntry, PreparedBuildMachineProgram,
};

pub(crate) use calls::invocation_error;

use crate::source_state::{TypedTrees, references::ComputationDependencyRows};
use demanded_values::{DemandedValues, settle_in_demand_order};
use diagnostics::{Diagnostic, DriverRefusalKind};

/// Evaluates everything `demand` asks of `program`.
#[cfg(test)]
pub(crate) fn evaluate_demanded_values(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<EvaluatedValues, Vec<Diagnostic>> {
    evaluate_demanded_values_with_timings(program, demand, accounting, &mut Default::default())
}

pub(crate) fn evaluate_demanded_values_with_timings(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    accounting: &mut SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<EvaluatedValues, Vec<Diagnostic>> {
    use artifacts::compile_timings::StageMeta;
    let start = timings.is_enabled().then(std::time::Instant::now);
    constants::retain_evaluation_entries(program)?;
    // Finding the demanded values changes no declaration's dependencies (a
    // layout demand only refreshes refusal rows), so one inventory of them
    // serves every kind and the demand order.
    let dependencies = ComputationDependencyRows::of(program);
    let demanded = demanded_declarations(
        program,
        demand.compilation,
        demand.layout_scopes,
        &dependencies,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    let mut layouts =
        fixed_layouts::Layouts::demanded(program, demand.layout_scopes, &demanded, &dependencies)?;
    let mut plans = domain_access_plans::AccessPlans::demanded(program, &demanded);
    let mut arguments =
        constants::Arguments::demanded(program, &demanded, demand.constant_providers);
    let mut initializers = constants::Initializers::demanded(
        program,
        &demanded,
        demand.layout_scopes,
        demand.constant_providers,
        &dependencies,
    )?;
    let mut non_layout_holders = Vec::new();
    for kind in [&plans as &dyn DemandedValues, &arguments, &initializers] {
        for value in 0..kind.len() {
            non_layout_holders.extend_from_slice(kind.holders(value));
        }
    }
    if let Some(start) = start {
        timings.add_completed(
            StageMeta::new(
                "preparation / discover values",
                "TypedTrees",
                "DemandedValues",
            ),
            start.elapsed().as_micros(),
        );
    }
    let first_program = timings.record_result(
        StageMeta::new(
            "preparation / check layout policies",
            "PolicyCalls",
            "CheckedPolicies",
        ),
        || {
            Ok::<_, Vec<Diagnostic>>(if layouts.len() == 0 {
                None
            } else {
                let mut bootstrap = PreparedBuildMachineProgram::prepare_for(
                    program,
                    demand.authority.clone(),
                    demand.compilation.purpose,
                    demand.source_consent.clone(),
                )?;
                let precompiled = layouts.precompile_plans(
                    program,
                    &bootstrap,
                    &non_layout_holders,
                    &dependencies,
                );
                bootstrap.precompile_layout_policies(precompiled);
                Some(bootstrap)
            })
        },
    )?;
    settle_in_demand_order(
        program,
        demand,
        &mut [&mut layouts, &mut plans, &mut arguments, &mut initializers],
        dependencies,
        first_program,
        accounting,
        timings,
    )?;
    let mut inputs = arguments.into_inputs();
    let (constants, constant_reaches) = initializers.into_inputs();
    accounting.record_constant_reaches(
        constant_reaches
            .rows()
            .iter()
            .map(|(symbol, reached)| (*symbol, reached.clone())),
    );
    inputs.extend(constants);
    Ok(EvaluatedValues {
        inputs,
        constant_reaches,
    })
}
