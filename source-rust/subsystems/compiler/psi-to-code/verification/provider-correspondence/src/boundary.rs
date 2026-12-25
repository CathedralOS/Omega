// Selects exact executable boundary applications from Terminal's retained
// catalog against `SelectedProviderPlanFacts`, pairing each demand with its
// checked body or compiler-intrinsic execution without reopening source
// expressions or rederiving intrinsic meaning.

use build_providers::plans::{ProviderBinding, ProviderPlan, ServiceSchema};
use diagnostics::Diagnostic;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;

pub struct CompilerIntrinsicPlanProvenance<'a> {
    pub plan: &'a ProviderPlan,
    pub semantic_schema: &'a ServiceSchema, // Contract classification authenticated before projecting a direct callable's selection coordinate.
    pub row_executions: &'a [Option<CompilerIntrinsicExecutionIdentity>], // Aligned 1:1 with `plan.rows`.
}

pub fn select_boundary_applications(
    provenance: &[CompilerIntrinsicPlanProvenance<'_>],
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    module: &terminal_psi::TerminalModule,
    demands: &terminal_psi::TerminalBoundaryApplicationDemands,
) -> Result<boundary_applications::TerminalBoundaryApplicationRealizations, Vec<Diagnostic>> {
    use boundary_applications::BoundaryApplicationRealization as Realization;
    let error = |message| {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid),
        ]
    };
    let plans = selected.plans();
    if plans.len() != provenance.len() {
        return Err(error(
            "boundary applications have misaligned selected-plan provenance",
        ));
    }
    let total_rows = if demands.rows().is_empty() {
        0
    } else {
        plans.iter().map(|plan| plan.rows.len()).sum()
    };
    let mut selected_rows = Vec::with_capacity(total_rows);
    for (plan, retained) in plans.iter().zip(provenance) {
        if plan != retained.plan
            || plan.rows.len() != retained.row_executions.len()
            || plan.rows.len() != plan.row_numeric_realizations.len()
        {
            return Err(error(
                "boundary applications have substituted or incomplete selected rows",
            ));
        }
        if demands.rows().is_empty() {
            continue;
        }
        let trait_name = plan
            .schema
            .identity_text(plan.schema.declaration.trait_name);
        let trait_package = plan.schema.declaration.trait_package_identity;
        for ((row, execution), realization) in plan
            .rows
            .iter()
            .zip(retained.row_executions)
            .zip(&plan.row_numeric_realizations)
        {
            let row_requirement = plan.identities.text(row.requirement_identity);
            selected_rows.push((
                plan,
                row,
                *execution,
                realization.as_deref(),
                trait_name,
                trait_package,
                row_requirement,
            ));
        }
    }
    let demand_count = demands.rows().len();
    // Build the sorted lookup index only when multiple demands scan more than
    // 8 rows so small plans avoid extra allocations.
    let row_index = (demand_count > 1 && selected_rows.len() > 8).then(|| {
        let mut index = selected_rows
            .iter()
            .enumerate()
            .filter_map(
                |(row_position, (_, _, _, _, trait_name, trait_package, row_requirement))| {
                    (*trait_name == *row_requirement)
                        .then_some(((*trait_name, *trait_package), row_position))
                },
            )
            .collect::<Vec<_>>();
        if index.len() > 1 && !index.is_sorted_by_key(|&(key, row_position)| (key, row_position)) {
            index.sort_unstable_by_key(|&(key, row_position)| (key, row_position));
        }
        index
    });
    let mut external_provider_index: Option<crate::external_providers::ExternalProviderIndex<'_>> =
        None;
    let mut checked_body_index: Option<crate::bodies::CheckedBodyIndex<'_>> = None;
    let mut rows = Vec::with_capacity(demand_count);
    for demand in demands.rows() {
        let requirement = demand.requirement();
        let overload = requirement.overload();
        let package = requirement.package();
        let (first, second) = if let Some(index) = &row_index {
            let key = (overload, package);
            let start = index.partition_point(|&(entry_key, _)| entry_key < key);
            let len = index[start..].partition_point(|&(entry_key, _)| entry_key == key);
            let matched = &index[start..start + len];
            (
                matched
                    .first()
                    .map(|&(_, row_position)| &selected_rows[row_position]),
                matched
                    .get(1)
                    .map(|&(_, row_position)| &selected_rows[row_position]),
            )
        } else {
            let mut matching = selected_rows.iter().filter(
                |(_, _, _, _, trait_name, trait_package, row_requirement)| {
                    *trait_name == overload
                        && *trait_package == package
                        && *row_requirement == overload
                },
            );
            (matching.next(), matching.next())
        };
        let (Some((plan, row, execution, external_realization, _, _, _)), None) = (first, second)
        else {
            return Err(error(&format!(
                "Terminal boundary application has no unique exact selected row: requirement `{}` in package {:?} at operation {:?}, {} selected matches; selected coordinates: {:?}",
                overload,
                package,
                demand.terminal_operation(),
                if first.is_none() { "no" } else { "multiple" },
                selected_rows
                    .iter()
                    .map(|(_, _, _, _, trait_name, trait_package, row_requirement)| (
                        *trait_name,
                        *trait_package,
                        *row_requirement,
                    ))
                    .collect::<Vec<_>>(),
            )));
        };
        let realization = match &row.binding {
            ProviderBinding::CompilerIntrinsic { .. } => {
                let provider_index =
                    if demand_count > 1 && module.interfaces.external_providers.len() > 8 {
                        Some(&*external_provider_index.get_or_insert_with(|| {
                            crate::external_providers::ExternalProviderIndex::build(
                                &module.interfaces.external_providers,
                                &module.identities,
                            )
                        }))
                    } else {
                        None
                    };
                let execution = crate::bodies::selected_external_execution_with_index(
                    &module.interfaces.external_providers,
                    provider_index,
                    &module.identities,
                    requirement.declaration(),
                    plan,
                    row,
                    *execution,
                    *external_realization,
                )
                .map_err(|message| {
                    vec![Diagnostic::error(message).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid,
                    )]
                })?;
                Realization::ExactCompilerIntrinsic {
                    execution: execution.ok_or_else(|| {
                        error("selected intrinsic has no canonical or admitted execution identity")
                    })?,
                }
            }
            ProviderBinding::CheckedAdapter { .. } => {
                let body_index = if demand_count > 1
                    && module.interfaces.boundary_application_candidates.len() > 8
                {
                    Some(
                        &*checked_body_index
                            .get_or_insert_with(|| crate::bodies::CheckedBodyIndex::build(module)),
                    )
                } else {
                    None
                };
                let body = crate::bodies::select_terminal_checked_body(
                    module, demand, plan, row, body_index,
                )
                .map_err(|diagnostic| vec![diagnostic])?;
                match &body.specialization {
                    Some(specialization) => Realization::SpecializedCheckedBody {
                        realization_template: specialization.template.clone(),
                        realization_machine: body.machine.clone(),
                        realization_state: body.state.clone(),
                        specialization_commitment: specialization.commitment,
                        realization_contract_commitment: body.contract,
                    },
                    None => Realization::NongenericCheckedBody {
                        realization_machine: body.machine.clone(),
                        realization_state: body.state.clone(),
                        realization_contract_commitment: body.contract,
                    },
                }
            }
            ProviderBinding::FunctionField { .. }
            | ProviderBinding::Import { .. }
            | ProviderBinding::Syscall { .. } => {
                return Err(error(
                    "Terminal boundary application has no checked-body or compiler-intrinsic realization",
                ));
            }
        };
        rows.push(
            boundary_applications::BoundaryApplicationRealizationCompanion::new(
                demand.terminal_operation(),
                *plan.identity_digest().as_bytes(),
                realization,
            )
            .map_err(error)?,
        );
    }
    boundary_applications::TerminalBoundaryApplicationRealizations::new(demands, rows)
        .map_err(error)
}
