// Support module for `target_supply` that resolves authored installation-reach
// service bounds against the selected provider bodies' call-graph closures.

use diagnostics::Diagnostic;
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::TerminalModule;

/// One completed Build binding for the reached boundary it supplies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedNativeSupply {
    pub boundary: BoundaryMachineId, // Reached boundary machine supplied by this Build binding.
    pub binding: build_providers::plans::EvaluatedNativeBinding, // Normalized locator and retained evaluation receipt.
}

/// Use the selected body's own closure to resolve each authored installation bound.
/// `analyses` are `module`'s call analyses or the refusal that building them
/// produced; the refusal applies only once a requirement needs the call graph.
pub(super) fn resolve_installation_reach(
    module: &TerminalModule,
    analyses: &crate::execution::CallAnalysesAccess<'_, '_>,
    installation_requirements: &[BoundaryMachineId],
    selected: build_providers::selections::SelectedProviderPlanFacts,
) -> Result<build_providers::selections::SelectedProviderPlanFacts, Vec<Diagnostic>> {
    let fail = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
        ]
    };
    if installation_requirements.is_empty() {
        return if module
            .interfaces
            .root_service_reach
            .installation_dependencies
            .is_empty()
        {
            Ok(selected)
        } else {
            Err(fail(
                "root installation reach has no authored requirement census".into(),
            ))
        };
    }
    let boundary = |id| {
        module
            .boundary_machine(id)
            .ok_or_else(|| fail(format!("installation reach lost exact boundary {id:?}")))
    };
    // Try direct 1-based indexing first since service IDs are normally dense
    // ordinals; fall back to binary search when the table is sparse.
    let service_name = |id: semantic_vocabulary::ServiceId| {
        let services = &module.interfaces.services;
        let service_index = (id.get() as usize)
            .checked_sub(1)
            .filter(|&index| services.get(index).is_some_and(|service| service.id == id))
            .or_else(|| {
                services
                    .binary_search_by_key(&id, |service| service.id)
                    .ok()
            });
        service_index
            .and_then(|index| module.identities.text(services[index].identity))
            .filter(|name| !name.is_empty())
            .map(std::sync::Arc::from)
            .ok_or_else(|| fail(format!("installation reach lost exact service {id:?}")))
    };
    let graph = analyses
        .get()
        .map_err(|error| fail(error.to_string()))?
        .calls();
    let mut rows = Vec::new();
    for row in target_provider_admission::selected_checked_invocation_rows(selected.plans(), module)
        .map_err(fail)?
    {
        for candidate in row.candidates {
            let supplied = candidate.conformance;
            if installation_requirements
                .binary_search(&supplied.boundary)
                .is_err()
            {
                continue;
            }
            let required = boundary(supplied.boundary)?;
            let reach = graph
                .service_reach_from(supplied.candidate, installation_requirements)
                .map_err(fail)?;
            let dependencies = reach
                .installation_dependencies
                .iter()
                .map(|dependency| {
                    module
                        .identities
                        .text(dependency.requirement_identity)
                        .filter(|identity| !identity.is_empty())
                        .map(std::sync::Arc::from)
                        .ok_or_else(|| {
                            fail(
                                "installation reach dependency has no exact callable identity"
                                    .into(),
                            )
                        })
                })
                .collect::<Result<_, _>>()?;
            let requirement_identity = row.plan.identities.text(row.row.requirement_identity);
            if module.identities.text(required.identity) != Some(requirement_identity) {
                return Err(fail(
                    "installation reach row differs from its selected requirement".into(),
                ));
            }
            rows.push(provider_correspondence::InstallationReachRow {
                requirement_identity: std::sync::Arc::from(requirement_identity),
                provider_plan_report_identity: row.plan.report_fingerprint(),
                provider_name: std::sync::Arc::from(row.plan.provider_type.as_ref()),
                realization_name: std::sync::Arc::from(
                    module
                        .identities
                        .text(supplied.candidate_identity)
                        .unwrap_or_default(),
                ),
                upper_bound: required
                    .published_service_ceiling
                    .iter()
                    .copied()
                    .map(service_name)
                    .collect::<Result<_, _>>()?,
                concrete_reach: reach
                    .concrete
                    .into_iter()
                    .map(service_name)
                    .collect::<Result<_, _>>()?,
                dependencies,
            });
        }
    }
    let (resolutions, identities) = provider_correspondence::resolve_installation_reach(rows)?;
    let selected = selected
        .with_installation_reach_resolutions(resolutions, &identities)
        .map_err(fail)?;
    selected.resolve_root_service_reach(module).map_err(fail)?;
    Ok(selected)
}
