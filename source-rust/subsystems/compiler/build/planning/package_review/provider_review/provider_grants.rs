//! Record the Build's acceptance on the exact provider plan selected for this target.
use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewProviderGrantSelectorKind;
use symbols::root_grants::AuthoredRootGrant;

pub(in crate::planning::package_review) fn by_plan(
    selected: &compiler::SelectedProviderResult,
    target: target::TargetProfile,
    module: &terminal_psi::TerminalModule,
    authored: &[AuthoredRootGrant],
) -> Result<Vec<Vec<PackageReviewProviderGrantSelectorKind>>, Vec<Diagnostic>> {
    let supply = selected.realization();
    let matched =
        compiler::selected_provider_grants(selected.plans(), authored, target, module, || {
            Ok(supply.execution_bindings(module)?.native)
        })
        .map_err(|error| vec![error])?;
    let mut grants = vec![Vec::new(); selected.plans().plans().len()];
    for (index, application) in matched {
        grants[index].push(PackageReviewProviderGrantSelectorKind::ProviderApplication(
            application.map(str::to_owned),
        ));
    }
    for plan in &mut grants {
        plan.sort();
        plan.dedup();
    }
    Ok(grants)
}
