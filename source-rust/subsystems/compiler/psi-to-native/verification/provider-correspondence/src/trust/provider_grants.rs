//! Match authored provider applications to the exact plan selected for the target.
use build_providers::plans::ProviderPlan;
use build_providers::selections::SelectedProviderPlanFacts;
use diagnostics::Diagnostic;
use symbols::root_grants::{AuthoredRootGrant, RootGrantSubject};

fn application_key(plan: &ProviderPlan) -> (&str, &str) {
    (
        &plan.provider_type,
        plan.identities.text(plan.provider_application),
    )
}

struct ProviderGrant<'grant> {
    index: usize,
    application: Option<&'grant str>,
}

/// Resolve a Build containing only provider grants against its selected target plans.
pub fn selected_provider_grants<'grant>(
    selected: &SelectedProviderPlanFacts,
    authored: &'grant [AuthoredRootGrant],
) -> Result<Vec<(usize, Option<&'grant str>)>, Diagnostic> {
    let (matched, unselected) = resolve_provider_grants(selected, authored)?;
    if matched.len() + unselected != authored.len() {
        return Err(Diagnostic::error(
            "a grant for a boundary requirement or an accepted machine requires its own admission check",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid));
    }
    Ok(matched
        .into_iter()
        .map(|grant| (grant.index, grant.application))
        .collect())
}

/// Also counts the grants for providers the Build selects only on other
/// targets: on this target they name no plan and grant nothing.
fn resolve_provider_grants<'grant>(
    selected: &SelectedProviderPlanFacts,
    authored_grants: &'grant [AuthoredRootGrant],
) -> Result<(Vec<ProviderGrant<'grant>>, usize), Diagnostic> {
    if authored_grants.is_empty() {
        return Ok((Vec::new(), 0));
    }
    let mut targets = selected.plans().iter().map(|plan| plan.target.as_str());
    let target = targets
        .next()
        .filter(|first| targets.all(|other| other == *first));
    let mut unselected = 0;
    let mut selected_rows = selected.plans().iter().enumerate().collect::<Vec<_>>();
    selected_rows.sort_unstable_by(|(_, left), (_, right)| {
        application_key(left).cmp(&application_key(right))
    });
    let mut resolved_authored = Vec::new();
    for authored in authored_grants {
        let RootGrantSubject::Provider {
            declaration,
            application,
        } = &authored.subject
        else {
            continue;
        };
        let lookup = |key: (&str, &str)| {
            let first = selected_rows.partition_point(|(_, plan)| application_key(plan) < key);
            let last = selected_rows.partition_point(|(_, plan)| application_key(plan) <= key);
            &selected_rows[first..last]
        };
        let mut matches = lookup((declaration.as_str(), application.as_deref().unwrap_or("")));
        if matches.is_empty()
            && let Some(app) = application.as_deref()
        {
            matches = lookup((app, app));
        }
        if matches.is_empty()
            && !authored.selected_targets.is_empty()
            && target.is_some_and(|target| {
                !authored
                    .selected_targets
                    .iter()
                    .any(|selected| selected == target)
            })
        {
            unselected += 1;
            continue;
        }
        let [(index, plan)] = matches else {
            return Err(Diagnostic::error(format!(
                "root grant `{}` has {} selected plans for its exact provider declaration and application",
                authored.selector,
                matches.len(),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid));
        };
        if plan.provider_type_package_identity != authored.subject_package {
            return Err(Diagnostic::error(format!(
                "root grant `{}` changes its provider package identity",
                authored.selector
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)
            .with_source_span(authored.source_span));
        }
        resolved_authored.push(ProviderGrant {
            index: *index,
            application: application.as_deref(),
        });
    }
    Ok((resolved_authored, unselected))
}
