// Support module for `native_execution` that binds reachable boundary demands,
// merges direct boundary leaf plans, and resolves compiler-intrinsic provenance.
use super::PreparedNativeExecution;
use diagnostics::Diagnostic;
use provider_correspondence::CompilerIntrinsicPlanProvenance;
use std::sync::Arc;
use target_bound_program::{NativeExecutionScope, ScopedProviderSelection};
use target_bound_program::{ScopedProviderBindings, builtins::SelectedCompilerBuiltin};
use target_bound_proposal::TerminalNativeRealizationProposal;

// Maps each plan in `selection` back to the `CompilerIntrinsicExecutionIdentity`
// slice and semantic schema owned by either the proposal's original selection or
// its `direct_boundary_leaves`, since scoped binding can promote direct leaves
// alongside original plans.
fn selected_intrinsic_provenance<'a>(
    proposal: &'a TerminalNativeRealizationProposal,
    selection: &'a build_providers::selections::SelectedProviderPlanFacts,
) -> Result<Vec<CompilerIntrinsicPlanProvenance<'a>>, Vec<Diagnostic>> {
    static NON_INTRINSIC_EXECUTION: [Option<
        native_intrinsics::CompilerIntrinsicExecutionIdentity,
    >; 1] = [None];
    if selection.plans().is_empty() {
        return Ok(Vec::new());
    }
    let original_plans = proposal.providers().selection.plans();
    let mut original_order = original_plans
        .iter()
        .enumerate()
        .map(|(position, plan)| (plan.name.as_ref(), position))
        .collect::<Vec<_>>();
    if !original_order.is_sorted_by_key(|(name, _)| *name) {
        original_order.sort_unstable_by_key(|(name, _)| *name);
    }
    let direct_leaves = &proposal.providers().direct_boundary_leaves;
    let mut direct_leaf_order: Option<Vec<(&str, usize)>> = None;
    selection
        .plans()
        .iter()
        .map(|plan| -> Result<_, Vec<Diagnostic>> {
            let original_first =
                original_order.partition_point(|(name, _)| *name < plan.name.as_ref());
            if let Some((_, position)) = original_order[original_first..]
                .iter()
                .take_while(|(name, _)| *name == plan.name.as_ref())
                .find(|(_, entry_position)| original_plans[*entry_position] == *plan)
            {
                let row_executions = proposal
                    .providers()
                    .intrinsic_executions
                    .get(*position)
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "native execution lost original intrinsic row custody",
                            )
                            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
                        ]
                    })?;
                return Ok(CompilerIntrinsicPlanProvenance {
                    plan,
                    semantic_schema: &plan.schema,
                    row_executions,
                });
            }
            let leaf_order = direct_leaf_order.get_or_insert_with(|| {
                let mut order = direct_leaves
                    .iter()
                    .enumerate()
                    .map(|(position, leaf)| (leaf.plan.name.as_ref(), position))
                    .collect::<Vec<_>>();
                if !order.is_sorted_by_key(|(name, _)| *name) {
                    order.sort_unstable_by_key(|(name, _)| *name);
                }
                order
            });
            let leaf_first = leaf_order.partition_point(|(name, _)| *name < plan.name.as_ref());
            let leaf = leaf_order[leaf_first..]
                .iter()
                .take_while(|(name, _)| *name == plan.name.as_ref())
                .map(|(_, entry_position)| &direct_leaves[*entry_position])
                .find(|leaf| leaf.plan == *plan)
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("native execution has an unowned direct plan")
                            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
                    ]
                })?;
            let row_executions: &[Option<native_intrinsics::CompilerIntrinsicExecutionIdentity>] =
                match &leaf.execution {
                    direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(identity) => {
                        std::slice::from_ref(identity)
                    }
                    direct_boundary_bindings::DirectBoundaryExecution::Foreign(_)
                    | direct_boundary_bindings::DirectBoundaryExecution::CheckedMachine {
                        ..
                    } => &NON_INTRINSIC_EXECUTION,
                };
            Ok(CompilerIntrinsicPlanProvenance {
                plan,
                semantic_schema: &leaf.satisfied_schema,
                row_executions,
            })
        })
        .collect::<Result<Vec<_>, _>>()
}
pub(super) fn callable_coverage(
    proposal: &TerminalNativeRealizationProposal,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    scope: &NativeExecutionScope,
    selection: &build_providers::selections::SelectedProviderPlanFacts,
) -> Result<boundary_applications::TerminalBoundaryApplicationCoverage, Vec<Diagnostic>> {
    let provenance = selected_intrinsic_provenance(proposal, selection)?;
    proposal.settle_scoped_boundary_applications(artifact, scope, selection, &provenance)
}

pub(super) fn bind(
    proposal: &TerminalNativeRealizationProposal,
    authorization: &psi_authorization::AdmittedTerminalArtifact,
    scope: NativeExecutionScope,
) -> Result<PreparedNativeExecution, Vec<Diagnostic>> {
    let artifact = authorization.artifact();
    let module = artifact.semantic_module();
    provider_admission::validate_task_activations(
        artifact.view(),
        &scope,
        &proposal.providers().selection,
        proposal.scope_source().root().target(),
    )?;
    let identity = |boundary: &terminal_psi::BoundaryMachineDeclaration| {
        module
            .identities
            .text(boundary.identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("native execution boundary has no exact identity")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
                ]
            })
    };
    let mut demand_names: Vec<&str> = Vec::new();
    let mut direct_demands: Vec<&str> = Vec::new();
    for boundary in module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| scope.reach().contains_boundary(boundary.id))
    {
        let name = identity(boundary)?;
        demand_names.push(name);
        if proposal
            .providers()
            .selection
            .selected_requirement_row(name)
            .is_some()
        {
            continue;
        }
        direct_demands.push(name);
    }
    if demand_names.len() > 1 {
        if !demand_names.is_sorted() {
            demand_names.sort_unstable();
        }
        demand_names.dedup();
    }
    let mut demands: Vec<Arc<str>> = demand_names.into_iter().map(Arc::from).collect();
    if direct_demands.len() > 1 {
        if !direct_demands.is_sorted() {
            direct_demands.sort_unstable();
        }
        direct_demands.dedup();
    }
    let mut direct = Vec::new();
    let mut external_bindings = proposal.providers().external_bindings.clone();
    if !direct_demands.is_empty() {
        for (index, leaf) in proposal
            .providers()
            .direct_boundary_leaves
            .iter()
            .enumerate()
        {
            if leaf.matches_any_requirement(&direct_demands) {
                direct.push(index);
                if let direct_boundary_bindings::DirectBoundaryExecution::Foreign(binding) =
                    &leaf.execution
                {
                    let binding = match binding {
                        Ok(binding) => binding,
                        Err(diagnostics) => return Err(diagnostics.clone()),
                    };
                    let mut prior = external_bindings.iter().filter(|row| {
                        row.target_name == binding.target_name
                            && row.requirement_identity == binding.requirement_identity
                    });
                    match (prior.next(), prior.next()) {
                        (Some(previous), None) if previous == binding => {}
                        (None, None) => external_bindings.push(binding.clone()),
                        _ => {
                            return Err(vec![
                                Diagnostic::error(
                                    "direct boundary has competing retained external bindings",
                                )
                                .with_refusal_kind(
                                    diagnostics::NativeRefusalKind::TargetSupplyInvalid,
                                ),
                            ]);
                        }
                    }
                }
            }
        }
    }
    let verified = direct_boundary_bindings::VerifiedDirectProviderSelection::check(
        module,
        &proposal.providers().selection,
        &proposal.providers().direct_boundary_leaves,
        scope.reach().emitted_reach(),
        &direct,
    )?;
    let checked = ScopedProviderSelection::bind(
        authorization,
        proposal.scope_source(),
        scope,
        &proposal.providers().direct_boundary_leaves,
        verified,
    )?;
    let scope = checked.scope();
    let selection = checked.selection();
    let intrinsic_provenance = selected_intrinsic_provenance(proposal, selection)?;
    let boundary_application_coverage = proposal.settle_scoped_boundary_applications(
        artifact,
        scope,
        selection,
        &intrinsic_provenance,
    )?;
    let compiler_builtins = SelectedCompilerBuiltin::select(
        selection,
        intrinsic_provenance.into_iter(),
        &demands,
        artifact.view(),
        &proposal.providers().direct_boundary_leaves,
    )?;
    // Canonicalize raw boundary demand names through the selected plan so
    // aliased requirements collapse onto one deduplicated demand entry.
    let mut demands_changed = false;
    for identity in &mut demands {
        let replacement = {
            let selected = selection.selected_requirement_identity(identity);
            (selected != identity.as_ref()).then(|| Arc::from(selected))
        };
        if let Some(replacement) = replacement {
            *identity = replacement;
            demands_changed = true;
        }
    }
    if demands_changed && demands.len() > 1 {
        if !demands.is_sorted() {
            demands.sort_unstable();
        }
        demands.dedup();
    }
    if std::env::var_os("OMEGA_TRACE_NATIVE_BOUNDARY").is_some() {
        // A missing settlement can originate before native admission. Show
        // the retained choices without changing which boundaries are used.
        let retained_boundary_count = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| scope.reach().contains_boundary(boundary.id))
            .count();
        let mut text = format!(
            "prepared native boundaries: entry={:?} total={} in_scope={} direct_leaves={} builtins={}\n",
            scope.reach().entry(),
            module.interfaces.boundary_machines.len(),
            retained_boundary_count,
            proposal.providers().direct_boundary_leaves.len(),
            compiler_builtins.len(),
        );
        for boundary in module.interfaces.boundary_machines.iter().take(16) {
            let retained = scope.reach().contains_boundary(boundary.id);
            let name = module.identities.text(boundary.identity);
            let selected =
                name.is_some_and(|name| selection.selected_requirement_row(name).is_some());
            let leaves = proposal
                .providers()
                .direct_boundary_leaves
                .iter()
                .filter(|leaf| {
                    leaf.plan.rows.iter().any(|row| {
                        name == Some(leaf.plan.identities.text(row.requirement_identity))
                    })
                })
                .count();
            let builtin = compiler_builtins
                .iter()
                .any(|row| row.boundary() == boundary.id);
            text.push_str(&format!(
                    "  id={:?} in_scope={retained} direct_leaves={leaves} selected={selected} builtin={builtin}\n",
                    boundary.id,
                ));
        }
        text.push_str(&format!(
            "prepared native boundaries omitted={}\n",
            module.interfaces.boundary_machines.len().saturating_sub(16),
        ));
        // Every field is a bounded numeric identity, count or boolean; also
        // cap the assembled record if an internal Debug spelling changes.
        let mut end = text.len().min(4096);
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        eprint!("{}", &text[..end]);
    }
    PreparedNativeExecution::from_binding(
        target_bound_program::issuer::BINDER,
        checked,
        ScopedProviderBindings {
            external_bindings,
            demands,
            compiler_builtins,
            boundary_application_coverage,
        },
    )
}
