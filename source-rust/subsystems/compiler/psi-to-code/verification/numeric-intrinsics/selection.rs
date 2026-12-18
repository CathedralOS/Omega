// Validates that every retained external provider realization demanded by the
// module belongs to its selected declaring owner.

use build_providers::plans::ProviderPlan;
use provider_correspondence::external_providers::{
    matches_external_selection, selected_sealed_native_provider,
};

// A selected external realization needs its exact declaring owner only where
// the module retains the requirement as a boundary or boundary application:
// native realization and intrinsic admission both execute selected rows by that
// demand, so a selected row nothing retains is never realized. Every consumer
// shares this one demand contract rather than asking for declarations of rows
// the program never executes.
pub fn validate_external_provider_owners(
    module: &terminal_psi::TerminalModule,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
) -> Result<(), String> {
    let mut retained = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|boundary| {
            module
                .identities
                .text(boundary.identity)
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    format!(
                        "retained Terminal boundary {:?} has no callable identity",
                        boundary.id,
                    )
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    for demand in &module.interfaces.boundary_application_demands {
        let identity = demand.requirement().overload();
        if identity.is_empty() {
            return Err("retained boundary application has no callable identity".into());
        }
        retained.push(identity);
    }
    retained.sort_unstable();
    retained.dedup();
    validate_retained_provider_owners(
        &module.interfaces.external_providers,
        &module.identities,
        selected,
        &retained,
    )
}

pub(crate) fn validate_retained_provider_owners(
    external_providers: &[terminal_psi::ExternalProviderConformance],
    identities: &terminal_psi::TerminalIdentityTable,
    facts: &build_providers::selections::SelectedProviderPlanFacts,
    retained: &[&str],
) -> Result<(), String> {
    let total_rows: usize = facts.plans().iter().map(|plan| plan.rows.len()).sum();
    // Build a sorted `(requirement, callable)` index only when both tables are
    // non-trivial so small selections avoid sorting and allocating.
    let external_index: Option<Vec<(&str, &str, usize)>> =
        (external_providers.len() > 8 && total_rows > 1).then(|| {
            let mut rows: Vec<(&str, &str, usize)> = external_providers
                .iter()
                .enumerate()
                .filter_map(|(provider_index, candidate)| {
                    if candidate.numeric_intrinsic.is_none()
                        || candidate.binding
                            != semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
                    {
                        return None;
                    }
                    let requirement_text = identities.text(candidate.requirement_identity)?;
                    let callable_text = identities.text(candidate.realization.callable)?;
                    Some((requirement_text, callable_text, provider_index))
                })
                .collect();
            if rows.len() > 1 && !rows.is_sorted_by_key(|row| (row.0, row.1)) {
                rows.sort_unstable_by_key(|row| (row.0, row.1));
            }
            rows
        });
    let requires_declaration =
        |plan: &ProviderPlan, row: &build_providers::plans::ProviderPlanRow| {
            !retained.is_empty()
                && retained.iter().any(|requirement| {
                    facts.selected_row_matches_requirement(
                        requirement,
                        plan.identities.text(row.requirement_identity),
                        plan.report_fingerprint(),
                    )
                })
        };
    for selected in facts.plans() {
        if selected.row_numeric_realizations.len() != selected.rows.len() {
            return Err("selected external declarations have incomplete row custody".into());
        }
        for (row, realization) in selected.rows.iter().zip(&selected.row_numeric_realizations) {
            let build_providers::plans::ProviderBinding::CompilerIntrinsic { machine } =
                &row.binding
            else {
                if realization.is_some() {
                    return Err("non-intrinsic row substituted an external realization".into());
                }
                continue;
            };
            if realization.as_ref().is_some_and(String::is_empty) {
                return Err("selected external realization has empty declaration identity".into());
            }
            let sealed = match realization.as_deref() {
                Some(realization) => selected_sealed_native_provider(
                    external_providers,
                    identities,
                    realization,
                    Some(realization),
                    selected,
                    row,
                )?,
                None => None,
            };
            if let Some(supply) = sealed
                && (identities.text(supply.requirement_identity)
                    != Some(selected.identities.text(row.requirement_identity))
                    || supply.requirement_package
                        != selected.schema.declaration.trait_package_identity)
            {
                return Err("selected sealed realization has another public requirement".into());
            }
            let check_candidate = |candidate: &terminal_psi::ExternalProviderConformance| {
                let owner = candidate
                    .provider
                    .as_ref()
                    .and_then(|provider| identities.text(provider.declaration.identity()));
                if owner != selected.provider_declaration.as_deref() {
                    return Err(
                        "selected external provider has a different exact declaring owner"
                            .to_owned(),
                    );
                }
                Ok(())
            };
            let mut found = false;
            if let Some(indexed) = &external_index {
                let requirement_text = selected.identities.text(row.requirement_identity);
                let key = (requirement_text, machine.as_str());
                let start = indexed.partition_point(|entry| (entry.0, entry.1) < key);
                for &(entry_req, entry_callable, provider_index) in &indexed[start..] {
                    if (entry_req, entry_callable) != key {
                        break;
                    }
                    let candidate = &external_providers[provider_index];
                    if matches_external_selection(candidate, identities, selected, row, machine)
                        && realization.as_ref().is_none_or(|realization| {
                            identities.text(candidate.realization.machine.identity())
                                == Some(realization.as_str())
                        })
                    {
                        found = true;
                        check_candidate(candidate)?;
                    }
                }
            } else {
                for candidate in external_providers.iter().filter(|candidate| {
                    matches_external_selection(candidate, identities, selected, row, machine)
                        && realization.as_ref().is_none_or(|realization| {
                            identities.text(candidate.realization.machine.identity())
                                == Some(realization.as_str())
                        })
                }) {
                    found = true;
                    check_candidate(candidate)?;
                }
            }
            if let Some(supply) = sealed {
                found = true;
                check_candidate(supply)?;
            }
            if realization.is_some() && !found && requires_declaration(selected, row) {
                return Err(format!(
                    "selected provider `{}` has no retained external implementation for `{}` (implementation `{}`)",
                    selected.provider_type,
                    selected.identities.text(row.requirement_identity),
                    realization.as_deref().unwrap_or_default(),
                ));
            }
        }
    }
    Ok(())
}
