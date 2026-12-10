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

fn check_requirement(
    grant: &AuthoredRootGrant,
    declaration: &str,
    callable: &str,
    module: &terminal_psi::TerminalModule,
    target: target::TargetProfile,
    selected: &[native_binding_admission::NativeBindingInput<'_>],
) -> Result<(), &'static str> {
    let mut matches = selected.iter().filter_map(|input| {
        let boundary = module.boundary_machine(input.boundary)?;
        let checked = boundary.declaration.as_ref()?;
        (module.identities.text(checked.source.semantic_declaration) == Some(declaration)
            && module.identities.text(checked.source.callable) == Some(callable))
        .then_some((input, checked))
    });
    let (Some((input, checked)), None) = (matches.next(), matches.next()) else {
        return Err("no unique native binding for its exact declaration and callable");
    };
    let receipt = input.binding.receipt();
    if input.binding.target() != target
        || grant.subject_package.is_none()
        || receipt.producer_package() != grant.subject_package
    {
        return Err("the selected binding has another target or package owner");
    }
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
    let bindings = if authored_grants
        .iter()
        .any(|grant| matches!(&grant.subject, RootGrantSubject::BoundaryRequirement { .. }))
    {
        native_bindings().map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)
        })?
    } else {
        Vec::new()
    };
    let selected_rows = if authored_grants
        .iter()
        .any(|grant| matches!(&grant.subject, RootGrantSubject::Provider { .. }))
    {
        let mut rows = selected.plans().iter().enumerate().collect::<Vec<_>>();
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
    } else {
        Vec::new()
    };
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
                check_requirement(authored, declaration, callable, module, target, &bindings)
                    .map_err(refusal)?;
                continue;
            }
            RootGrantSubject::AcceptedMachine { .. } => {
                return Err(refusal(
                    "an accepted machine requires its own admission check",
                ));
            }
        };
        let lookup = |key: (&str, &str)| {
            let first = selected_rows.partition_point(|(_, plan)| application_key(plan) < key);
            let width =
                selected_rows[first..].partition_point(|(_, plan)| application_key(plan) <= key);
            &selected_rows[first..first + width]
        };
        let mut matches = lookup((declaration.as_str(), application.as_deref().unwrap_or("")));
        if matches.is_empty()
            && let Some(app) = application.as_deref()
        {
            matches = lookup((app, app));
        }
        if matches.is_empty()
            && !authored.selected_targets.is_empty()
            && !authored
                .selected_targets
                .iter()
                .any(|selected| selected == target.target_name())
        {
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
        resolved_authored.push((*index, application.as_deref()));
    }
    Ok(resolved_authored)
}
