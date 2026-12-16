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
pub(crate) use frontier::{DeferredRequestFrontier, PreCheckEvaluation};

mod demands;
pub(crate) use demands::{demanded_declarations, from_supplied_roots};

#[path = "constants/constants.rs"]
mod constants;
pub(crate) use constants::validate_constant_evaluations;

#[path = "calls/calls.rs"]
mod calls;
pub(crate) mod side_table;
mod typed_invocation;
pub(crate) use calls::{
    InvocationTarget, PlannedCall, PreparedBuildMachineEntry, PreparedBuildMachineProgram,
};
pub use side_table::{
    SideTableContext, SideTableEvaluatedValues, SideTableExecutionRequest, SideTableSettledValues,
    build_time_value_to_prepared_const, decode_access_plan_from_side_tables,
    evaluate_demanded_values_from_side_tables, execute_invocation_from_side_tables,
    lower_invocation_from_side_tables, prepare_constants_from_side_tables,
    prepare_domain_access_plans_from_side_tables, prepare_fixed_layouts_from_side_tables,
    settle_side_table_demands, validate_layout_from_side_tables,
};

pub(crate) use calls::invocation_error;

use crate::source_state::{TypedTrees, references::ComputationDependencyRows};
use demanded_values::{DemandedValues, settle_in_demand_order};
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbols::SymbolHandle;

/// Symbols of `reflect::callable` machines and their states, collected once
/// before scanning expressions so non-reflection calls avoid machine/state
/// table lookups and programs without `reflect::callable` skip the scan.
pub(super) fn reflect_callable_targets(typed: &TypedTrees) -> Vec<SymbolHandle> {
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    let mut targets = Vec::new();
    for machine in typed.machines() {
        if typed.core_vocabulary(machine.symbol)
            == Some(CoreVocabulary::Reflection(ReflectionDeclaration::Callable))
        {
            targets.push(machine.symbol);
            targets.extend(typed.machine_states(machine).iter().map(|s| s.symbol));
        }
    }
    targets
}

/// Pre-indexed `LayoutStorageData` declarations and closed generic-instance
/// data types whose `generic_instance` names one, letting flat
/// `type_reference_rows()` scans skip `layout_storage_arguments` on ordinary
/// `Named` and `Generic` types.
pub(super) struct LayoutStorageCandidates {
    layout_data_symbols: Vec<SymbolHandle>,
    instance_symbols: Vec<SymbolHandle>,
}

impl LayoutStorageCandidates {
    pub(super) fn of(typed: &TypedTrees) -> Self {
        use language_core::sealed_intrinsics::SealedIntrinsic;
        use typed_trees::source_state::types::TypeReferenceNode;

        let mut layout_data_symbols = Vec::new();
        for definition in typed.data_definitions() {
            if typed.core_layout_declaration(definition.symbol, SealedIntrinsic::LayoutStorageData)
            {
                layout_data_symbols.push(definition.symbol);
            }
        }
        let mut instance_symbols = Vec::new();
        if !layout_data_symbols.is_empty() {
            for definition in typed.data_definitions() {
                if let Some(instance) = definition.generic_instance
                    && let TypeReferenceNode::Generic { base_symbol, .. } =
                        typed.type_reference_table.type_reference(instance)
                    && layout_data_symbols.contains(base_symbol)
                {
                    instance_symbols.push(definition.symbol);
                }
            }
        }
        Self {
            layout_data_symbols,
            instance_symbols,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.layout_data_symbols.is_empty()
    }

    #[inline]
    fn contains_symbol(symbols: &[SymbolHandle], needle: &SymbolHandle) -> bool {
        match symbols {
            [] => false,
            [only] => only == needle,
            many => many.contains(needle),
        }
    }

    pub(super) fn may_match(
        &self,
        typed: &TypedTrees,
        reference: typed_trees::source_state::types::TypeReferenceHandle,
        node: &typed_trees::source_state::types::TypeReferenceNode,
    ) -> bool {
        use typed_trees::source_state::types::TypeReferenceNode;
        if self.layout_data_symbols.is_empty() {
            return false;
        }
        let target = if matches!(node, TypeReferenceNode::Constrained { .. }) {
            let unconstrained = typed
                .type_reference_table
                .unconstrained_type_reference(reference);
            typed.type_reference_table.type_reference(unconstrained)
        } else {
            node
        };
        match target {
            TypeReferenceNode::Generic {
                base_symbol,
                lifetime_arguments,
                ..
            } => {
                lifetime_arguments.is_empty()
                    && Self::contains_symbol(&self.layout_data_symbols, base_symbol)
            }
            TypeReferenceNode::Named { symbol, .. } => {
                Self::contains_symbol(&self.instance_symbols, symbol)
            }
            _ => false,
        }
    }
}

/// Evaluates everything `demand` asks of `program`.
#[cfg(test)]
pub(crate) fn evaluate_demanded_values(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<EvaluatedValues, Vec<Diagnostic>> {
    evaluate_demanded_values_with_timings(program, demand, accounting, &mut Default::default())
}

fn specialized_scopes(
    program: &TypedTrees,
    demand: &ValueDemand<'_>,
    entries: &[(prepared_source::EntryApplication, SymbolHandle)],
) -> Result<Vec<FixedLayoutTargetScope>, Vec<Diagnostic>> {
    let mut scopes = demand.layout_scopes.to_vec();
    for (application, closed) in entries {
        let handle = application.in_source(program).ok_or_else(|| {
            vec![
                Diagnostic::error("specialized layout entry belongs to another source")
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]
        })?;
        let template = program
            .expression_table
            .static_machine_application(handle)
            .registration_operation;
        for scope in &mut scopes {
            if scope.entry_declarations.contains(&template)
                && !scope.entry_declarations.contains(closed)
            {
                scope.entry_declarations.push(*closed);
            }
        }
    }
    if program.captured_machine_applications.is_empty() {
        return Ok(scopes);
    }
    for scope in &mut scopes {
        for selection in &scope.provider_declarations {
            if !selection.provider_type.applied {
                continue;
            }
            let handle =
                provider_choice_inputs::source_application(selection.provider_type.application);
            if !program.product_operand_applications.is_valid(handle) {
                continue;
            }
            let operand = program.product_operand_applications.get(handle);
            let Some(record) = operand.implementation.as_ref() else {
                continue;
            };
            for (_, capture) in program.captured_machine_applications.iter() {
                if capture.conformance_application.declaration == record.declaration
                    && capture.conformance_application.identity_encoding == record.identity_encoding
                    && program
                        .expression_table
                        .static_machine_application(capture.binding_application())
                        .lexical_owner
                        == operand.owner
                {
                    for declaration in &capture.declarations {
                        if !scope.entry_declarations.contains(&declaration.instance) {
                            scope.entry_declarations.push(declaration.instance);
                        }
                    }
                }
            }
        }
    }
    Ok(scopes)
}

/// A machine or data specialization can close a const argument expression that
/// was open in its template (`u<bits::<T>()>`, `[u8; bits::<T>()]`). Settle
/// those newly closed expressions using the same checked evaluator and
/// accounting as the initial demand pass.
pub(crate) fn evaluate_specialized_const_arguments(
    program: &mut TypedTrees,
    demand: &ValueDemand<'_>,
    entries: &[(prepared_source::EntryApplication, SymbolHandle)],
    accounting: &mut SourceCompletionAccounting,
) -> Result<Vec<prepared_source::ValueInputs>, Vec<Diagnostic>> {
    let scopes = specialized_scopes(program, demand, entries)?;
    let dependencies = ComputationDependencyRows::of(program);
    let demanded = demanded_declarations(
        program,
        demand.compilation,
        &scopes,
        &dependencies,
        demand.deferred_subject_machines,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    let mut arguments =
        constants::Arguments::demanded(program, &demanded, demand.constant_providers);
    if arguments.len() == 0 {
        return Ok(Vec::new());
    }
    settle_in_demand_order(
        program,
        demand,
        &mut [&mut arguments],
        std::sync::Arc::new(dependencies),
        None,
        Some(std::sync::Arc::new(demanded)),
        accounting,
        &mut Default::default(),
    )?;
    Ok(arguments.into_inputs())
}

/// A closed call can introduce a storage type that did not exist when its
/// template's constants were evaluated. Settle only missing target layouts,
/// using the same declaration closure, policy execution and accounting as the
/// original demands. Give stage 04 the layout tables alone.
pub(crate) fn evaluate_specialized_layouts(
    program: &TypedTrees,
    demand: &ValueDemand<'_>,
    entries: &[(prepared_source::EntryApplication, SymbolHandle)],
    accounting: &mut SourceCompletionAccounting,
) -> Result<Option<crate::source_state::layout_storage::EvaluatedLayoutTables>, Vec<Diagnostic>> {
    let scopes = specialized_scopes(program, demand, entries)?;
    if !fixed_layouts::has_missing_closed_storage(program, &scopes) {
        return Ok(None);
    }
    let dependencies = ComputationDependencyRows::of(program);
    let checked = demanded_declarations(
        program,
        demand.compilation,
        &scopes,
        &dependencies,
        demand.deferred_subject_machines,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
        ]
    })?;
    let mut layouts = fixed_layouts::Layouts::inventory(program, &scopes, &checked, &dependencies)?;
    layouts.retain_missing_targets(program);
    if layouts.len() == 0 {
        return Ok(None);
    }
    let mut evaluated = program.clone();
    let shared_dependencies = std::sync::Arc::new(dependencies);
    settle_in_demand_order(
        &mut evaluated,
        demand,
        &mut [&mut layouts],
        shared_dependencies,
        None,
        Some(std::sync::Arc::new(checked)),
        accounting,
        &mut Default::default(),
    )?;
    Ok(Some(
        crate::source_state::layout_storage::EvaluatedLayoutTables::from_evaluated(evaluated),
    ))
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
        demand.deferred_subject_machines,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })?;
    let mut layouts =
        fixed_layouts::Layouts::demanded(program, demand.layout_scopes, &demanded, &dependencies)?;
    let layout_root_count: usize = (0..layouts.len())
        .map(|value| (&layouts as &dyn DemandedValues).roots(value).len())
        .sum();
    let mut layout_roots = Vec::with_capacity(layout_root_count);
    for value in 0..layouts.len() {
        layout_roots.extend_from_slice((&layouts as &dyn DemandedValues).roots(value));
    }
    let (mut plans, mut arguments, mut initializers) = if worker_budget::current_workers() > 1 {
        let (plans_res, (arguments, init_res)) = worker_budget::join(
            || {
                domain_access_plans::AccessPlans::demanded(
                    program,
                    demand.compilation,
                    demand.layout_scopes,
                    demand.constant_providers.build,
                    &layout_roots,
                    &dependencies,
                )
            },
            || {
                worker_budget::join(
                    || {
                        constants::Arguments::demanded(
                            program,
                            &demanded,
                            demand.constant_providers,
                        )
                    },
                    || {
                        constants::Initializers::demanded(
                            program,
                            &demanded,
                            demand.layout_scopes,
                            demand.constant_providers,
                            &dependencies,
                        )
                    },
                )
            },
        );
        let plans = plans_res.map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
            ]
        })?;
        (plans, arguments, init_res?)
    } else {
        let plans = domain_access_plans::AccessPlans::demanded(
            program,
            demand.compilation,
            demand.layout_scopes,
            demand.constant_providers.build,
            &layout_roots,
            &dependencies,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
            ]
        })?;
        let arguments =
            constants::Arguments::demanded(program, &demanded, demand.constant_providers);
        let initializers = constants::Initializers::demanded(
            program,
            &demanded,
            demand.layout_scopes,
            demand.constant_providers,
            &dependencies,
        )?;
        (plans, arguments, initializers)
    };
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
    let demanded_shared = std::sync::Arc::new(demanded);
    let shared_dependencies = std::sync::Arc::new(dependencies);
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
                let non_layout_kinds: [&dyn DemandedValues; 3] =
                    [&plans, &arguments, &initializers];
                let holder_count: usize = non_layout_kinds
                    .iter()
                    .flat_map(|kind| (0..kind.len()).map(|value| kind.holders(value).len()))
                    .sum();
                let mut non_layout_holders = Vec::with_capacity(holder_count);
                for kind in non_layout_kinds {
                    for value in 0..kind.len() {
                        non_layout_holders.extend_from_slice(kind.holders(value));
                    }
                }
                let mut bootstrap = PreparedBuildMachineProgram::prepare_for(
                    program,
                    demand.authority.clone(),
                    demand.compilation.purpose,
                    demand.source_consent.clone(),
                )?
                .with_demanded(Some(std::sync::Arc::clone(&demanded_shared)))
                .with_source_dependencies(Some(std::sync::Arc::clone(&shared_dependencies)));
                let precompiled = layouts.precompile_plans(
                    program,
                    &bootstrap,
                    &non_layout_holders,
                    &shared_dependencies,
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
        shared_dependencies,
        first_program,
        Some(std::sync::Arc::clone(&demanded_shared)),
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
    let demanded =
        std::sync::Arc::try_unwrap(demanded_shared).unwrap_or_else(|shared| (*shared).clone());
    Ok(EvaluatedValues {
        inputs,
        constant_reaches,
        demanded,
    })
}
