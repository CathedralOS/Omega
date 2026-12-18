// Matches authored root grants against the target's selected provider plans and native bindings.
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

type BindingRequirementEntry<'a> = (
    (&'a str, &'a str),
    usize,
    &'a terminal_psi::CheckedBoundaryCallable,
);

fn check_requirement(
    grant: &AuthoredRootGrant,
    declaration: &str,
    callable: &str,
    module: &terminal_psi::TerminalModule,
    target: target::TargetProfile,
    selected: &[native_binding_admission::NativeBindingInput<'_>],
    binding_index: Option<&[BindingRequirementEntry<'_>]>,
) -> Result<(), &'static str> {
    let (first, second) = if let Some(index) = binding_index {
        let key = (declaration, callable);
        let start = index.partition_point(|&(k, _, _)| k < key);
        let len = index[start..].partition_point(|&(k, _, _)| k == key);
        let matched = &index[start..start + len];
        (
            matched
                .first()
                .map(|&(_, pos, checked)| (&selected[pos], checked)),
            matched
                .get(1)
                .map(|&(_, pos, checked)| (&selected[pos], checked)),
        )
    } else {
        let mut matches = selected.iter().filter_map(|input| {
            let boundary = module.boundary_machine(input.boundary)?;
            let checked = boundary.declaration.as_ref()?;
            (module.identities.text(checked.source.semantic_declaration) == Some(declaration)
                && module.identities.text(checked.source.callable) == Some(callable))
            .then_some((input, checked))
        });
        (matches.next(), matches.next())
    };
    let (Some((input, checked)), None) = (first, second) else {
        return Err("no unique native binding for its exact declaration and callable");
    };
    let receipt = input.binding.receipt();
    if input.binding.target() != target
        || grant.subject_package.is_none()
        || receipt.producer_package() != grant.subject_package
    {
        return Err("the selected binding has another target or package owner");
    }
    // All-zero contract means no checked contract was bound at Build time.
    if checked.source.contract == [0; 32]
        || !receipt.build_origin().is_some_and(|origin| {
            input.identities.text(origin.requirement_identity) == Some(callable)
        })
    {
        return Err("the binding has no completed Build occurrence for this checked requirement");
    }
    Ok(())
}

/// Check every root grant. Only named providers contribute a grant to a provider plan.
pub fn selected_provider_grants<'grant, 'native>(
    selected: &SelectedProviderPlanFacts,
    authored_grants: &'grant [AuthoredRootGrant],
    target: target::TargetProfile,
    module: &terminal_psi::TerminalModule,
    native_bindings: impl FnOnce() -> Result<
        Vec<native_binding_admission::NativeBindingInput<'native>>,
        String,
    >,
) -> Result<Vec<(usize, Option<&'grant str>)>, Diagnostic> {
    if authored_grants.is_empty() {
        return Ok(Vec::new());
    }
    let mut boundary_requirement_count = 0usize;
    let mut provider_grant_count = 0usize;
    for grant in authored_grants {
        match &grant.subject {
            RootGrantSubject::BoundaryRequirement { .. } => boundary_requirement_count += 1,
            RootGrantSubject::Provider { .. } => provider_grant_count += 1,
            RootGrantSubject::AcceptedMachine { .. } => {}
        }
    }
    let bindings = if boundary_requirement_count > 0 {
        native_bindings().map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)
        })?
    } else {
        Vec::new()
    };
    // Only build sorted lookup indices when we have multiple grants and >8 candidates;
    // for a single grant or tiny slice, a direct linear scan avoids allocating and sorting.
    let binding_index = (boundary_requirement_count > 1 && bindings.len() > 8).then(|| {
        let mut index = bindings
            .iter()
            .enumerate()
            .filter_map(|(pos, input)| {
                let boundary = module.boundary_machine(input.boundary)?;
                let checked = boundary.declaration.as_ref()?;
                let declaration = module
                    .identities
                    .text(checked.source.semantic_declaration)?;
                let callable = module.identities.text(checked.source.callable)?;
                Some(((declaration, callable), pos, checked))
            })
            .collect::<Vec<_>>();
        if index.len() > 1 && !index.is_sorted_by_key(|&(key, pos, _)| (key, pos)) {
            index.sort_unstable_by_key(|&(key, pos, _)| (key, pos));
        }
        index
    });
    let plans = selected.plans();
    let selected_rows = (provider_grant_count > 1 && plans.len() > 8).then(|| {
        let mut rows = plans.iter().enumerate().collect::<Vec<_>>();
        if rows.len() > 1
            && !rows.is_sorted_by(|(_, left), (_, right)| {
                application_key(left) <= application_key(right)
            })
        {
            rows.sort_unstable_by(|(_, left), (_, right)| {
                application_key(left).cmp(&application_key(right))
            });
        }
        rows
    });
    let mut resolved_authored = Vec::with_capacity(authored_grants.len());
    for authored in authored_grants {
        let refusal = |reason: &str| {
            Diagnostic::error(format!("root grant `{}`: {reason}", authored.selector))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)
                .with_source_span(authored.source_span)
        };
        let (declaration, application) = match &authored.subject {
            RootGrantSubject::Provider {
                declaration,
                application,
            } => (declaration, application),
            RootGrantSubject::BoundaryRequirement {
                declaration,
                callable,
            } => {
                check_requirement(
                    authored,
                    declaration,
                    callable,
                    module,
                    target,
                    &bindings,
                    binding_index.as_deref(),
                )
                .map_err(refusal)?;
                continue;
            }
            RootGrantSubject::AcceptedMachine { .. } => {
                return Err(refusal(
                    "an accepted machine requires its own admission check",
                ));
            }
        };
        // Try `(declaration, application)` first; fall back to `(application, application)`
        // only when no primary match exists so self-named applications still resolve.
        let primary_key = (declaration.as_str(), application.as_deref().unwrap_or(""));
        let fallback_key = application.as_deref().map(|app| (app, app));
        let (match_count, matched_plan) = if let Some(rows) = selected_rows.as_deref() {
            let lookup = |key: (&str, &str)| {
                let first = rows.partition_point(|(_, plan)| application_key(plan) < key);
                let width = rows[first..].partition_point(|(_, plan)| application_key(plan) <= key);
                &rows[first..first + width]
            };
            let mut matches = lookup(primary_key);
            if matches.is_empty()
                && let Some(fallback) = fallback_key
            {
                matches = lookup(fallback);
            }
            (matches.len(), (matches.len() == 1).then(|| matches[0]))
        } else {
            let mut primary_count = 0usize;
            let mut primary_first = None;
            let mut fallback_count = 0usize;
            let mut fallback_first = None;
            for (index, plan) in plans.iter().enumerate() {
                let key = application_key(plan);
                if key == primary_key {
                    primary_count += 1;
                    if primary_count == 1 {
                        primary_first = Some((index, plan));
                    }
                } else if fallback_key == Some(key) {
                    fallback_count += 1;
                    if fallback_count == 1 {
                        fallback_first = Some((index, plan));
                    }
                }
            }
            if primary_count > 0 {
                (
                    primary_count,
                    (primary_count == 1).then_some(primary_first).flatten(),
                )
            } else if fallback_key.is_some() {
                (
                    fallback_count,
                    (fallback_count == 1).then_some(fallback_first).flatten(),
                )
            } else {
                (0, None)
            }
        };
        // A Build row that explicitly selects other targets names no plan on this host.
        if match_count == 0
            && !authored.selected_targets.is_empty()
            && !authored
                .selected_targets
                .iter()
                .any(|selected| selected == target.target_name())
        {
            continue;
        }
        let Some((index, plan)) = matched_plan else {
            return Err(Diagnostic::error(format!(
                "root grant `{}` has {match_count} selected plans for its exact provider declaration and application",
                authored.selector,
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
        resolved_authored.push((index, application.as_deref()));
    }
    Ok(resolved_authored)
}
