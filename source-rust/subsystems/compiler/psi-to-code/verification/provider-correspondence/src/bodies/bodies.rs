// Selected execution bodies: Psi's checked bodies, external numeric/sealed
// execution meaning, and pre-optimization installed callback helper roots.
//
// `select_terminal_checked_body` joins a selected `ProviderPlanRow` to a unique
// `BoundaryApplicationCandidate` in the accepted module, optionally using
// `CheckedBodyIndex` (sorted by `(selection_identity, selection_package)`) to
// narrow repeated lookups without scanning the whole table.
// `selected_external_execution` joins the selected external leaf to Psi's exact
// satisfaction edge and reconciles retained sealed or numeric execution meaning.

// Scope boundary: `select_terminal_checked_body` joins selected rows to Psi's
// checked declaration and application inventory without reconstructing source
// conformance or specialization. A generic declaration is eligible policy,
// never a substitute for the distinct closed-body roster a concrete application
// must supply, and a same-signature provider or a declaration from another
// package cannot replace the selected realization.

mod callback_roots;

pub use callback_roots::CallbackProviderDeclarations;

use crate::external_providers::reconcile_numeric_meaning;
use build_providers::plans::{ProviderBinding, ProviderPlan};
use diagnostics::Diagnostic;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;

struct CheckedBodySelection<'plan> {
    callable: &'plan str,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    target: &'plan str,
}

impl<'plan> CheckedBodySelection<'plan> {
    fn new(
        plan: &'plan ProviderPlan,
        row: &build_providers::plans::ProviderPlanRow,
    ) -> Result<Self, Diagnostic> {
        let ProviderBinding::CheckedAdapter {
            machine_identity,
            machine_package_identity,
        } = &row.binding
        else {
            return Err(Diagnostic::error(format!(
                "ProviderPlan `{}` is not a checked-body selection",
                plan.name
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid));
        };
        if *machine_package_identity != plan.origin_package_identity {
            return Err(
                Diagnostic::error("selected checked body belongs to a different package")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid,
                    ),
            );
        }
        Ok(Self {
            callable: plan.identity_text(*machine_identity),
            package: *machine_package_identity,
            target: &plan.target,
        })
    }

    fn matches(
        &self,
        callable: &str,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        target: Option<&str>,
    ) -> bool {
        callable == self.callable
            && package == self.package
            && target.is_none_or(|target| target == self.target)
    }
}

pub(crate) struct CheckedBodyIndex<'module> {
    by_selection: Vec<(
        (
            &'module str,
            Option<semantic_vocabulary::PackageKeyIdentity>,
        ),
        usize,
        &'module terminal_psi::BoundaryApplicationCandidate,
    )>,
}

impl<'module> CheckedBodyIndex<'module> {
    pub(crate) fn build(module: &'module terminal_psi::TerminalModule) -> Self {
        let mut by_selection = module
            .interfaces
            .boundary_application_candidates
            .iter()
            .enumerate()
            .filter_map(|(candidate_position, candidate)| {
                let callable = module.identities.text(candidate.selection_identity)?;
                Some((
                    (callable, candidate.selection_package),
                    candidate_position,
                    candidate,
                ))
            })
            .collect::<Vec<_>>();
        if by_selection.len() > 1
            && !by_selection
                .is_sorted_by_key(|&(key, candidate_position, _)| (key, candidate_position))
        {
            by_selection
                .sort_unstable_by_key(|&(key, candidate_position, _)| (key, candidate_position));
        }
        Self { by_selection }
    }

    fn candidates(
        &self,
        callable: &str,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> &[(
        (
            &'module str,
            Option<semantic_vocabulary::PackageKeyIdentity>,
        ),
        usize,
        &'module terminal_psi::BoundaryApplicationCandidate,
    )] {
        let key = (callable, package);
        let start = self
            .by_selection
            .partition_point(|&(entry_key, _, _)| entry_key < key);
        let len = self.by_selection[start..].partition_point(|&(entry_key, _, _)| entry_key == key);
        &self.by_selection[start..start + len]
    }
}

pub(crate) fn select_terminal_checked_body<'module>(
    module: &'module terminal_psi::TerminalModule,
    demand: &terminal_psi::TerminalBoundaryApplicationDemand,
    plan: &ProviderPlan,
    row: &build_providers::plans::ProviderPlanRow,
    index: Option<&CheckedBodyIndex<'module>>,
) -> Result<&'module terminal_psi::CheckedMachineDeclaration, Diagnostic> {
    let selection = CheckedBodySelection::new(plan, row)?;
    let (first, second) = if let Some(index) = index {
        let mut candidates = index
            .candidates(selection.callable, selection.package)
            .iter()
            .map(|&(_, _, candidate)| candidate)
            .filter(|candidate| {
                candidate.requirement == *demand.requirement()
                    && candidate.application == *demand.application()
                    && candidate
                        .target
                        .as_deref()
                        .is_none_or(|target| target == selection.target)
            });
        (candidates.next(), candidates.next())
    } else {
        let mut candidates = module
            .interfaces
            .boundary_application_candidates
            .iter()
            .filter(|candidate| {
                candidate.requirement == *demand.requirement()
                    && candidate.application == *demand.application()
                    && module
                        .identities
                        .text(candidate.selection_identity)
                        .is_some_and(|callable| {
                            selection.matches(
                                callable,
                                candidate.selection_package,
                                candidate.target.as_deref(),
                            )
                        })
            });
        (candidates.next(), candidates.next())
    };
    match (first, second) {
        (Some(candidate), None) => Ok(&candidate.body),
        _ => Err(Diagnostic::error(
            "selected boundary body has no unique checked Terminal candidate",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)),
    }
}

pub(crate) fn selected_external_execution_with_index(
    external_providers: &[terminal_psi::ExternalProviderConformance],
    index: Option<&crate::external_providers::ExternalProviderIndex<'_>>,
    identities: &terminal_psi::TerminalIdentityTable,
    requirement: &terminal_psi::NominalDeclarationIdentity,
    plan: &ProviderPlan,
    row: &build_providers::plans::ProviderPlanRow,
    retained: Option<CompilerIntrinsicExecutionIdentity>,
    realization: Option<&str>,
) -> Result<Option<CompilerIntrinsicExecutionIdentity>, String> {
    let requirement = identities
        .text(requirement.identity())
        .ok_or("numeric provider requirement has no nominal identity")?;
    let sealed = if let Some(index) = index {
        crate::external_providers::selected_sealed_native_provider_indexed(
            index,
            identities,
            requirement,
            realization,
            plan,
            row,
        )?
    } else {
        crate::external_providers::selected_sealed_native_provider(
            external_providers,
            identities,
            requirement,
            realization,
            plan,
            row,
        )?
    };
    if let Some(candidate) = sealed {
        let expected =
            crate::external_providers::canonical_external_execution(candidate, &plan.target)?
                .ok_or("sealed native provider lost its canonical execution meaning")?;
        return crate::external_providers::reconcile_sealed_execution(expected, retained)
            .map(Some)
            .map_err(str::to_owned);
    }
    let candidate = if let Some(index) = index {
        crate::external_providers::selected_numeric_provider_indexed(
            index,
            identities,
            requirement,
            realization,
            plan,
            row,
        )?
    } else {
        crate::external_providers::selected_numeric_provider(
            external_providers,
            identities,
            requirement,
            realization,
            plan,
            row,
        )?
    };
    let Some(candidate) = candidate else {
        if retained.is_some_and(|execution| !execution.is_numeric()) {
            return Err(
                "selected nonnumeric compiler execution has no exact admitted native meaning"
                    .into(),
            );
        }
        reconcile_numeric_meaning(None, retained)?;
        return Ok(retained);
    };
    let meaning = candidate
        .numeric_intrinsic
        .ok_or("numeric provider has no canonical meaning")?;
    let execution = CompilerIntrinsicExecutionIdentity::from(meaning);
    if retained.is_some() {
        reconcile_numeric_meaning(Some(meaning), retained)?;
    }
    Ok(Some(execution))
}

pub fn selected_external_execution(
    external_providers: &[terminal_psi::ExternalProviderConformance],
    identities: &terminal_psi::TerminalIdentityTable,
    requirement: &terminal_psi::NominalDeclarationIdentity,
    plan: &ProviderPlan,
    row: &build_providers::plans::ProviderPlanRow,
    retained: Option<CompilerIntrinsicExecutionIdentity>,
    realization: Option<&str>,
) -> Result<Option<CompilerIntrinsicExecutionIdentity>, String> {
    selected_external_execution_with_index(
        external_providers,
        None,
        identities,
        requirement,
        plan,
        row,
        retained,
        realization,
    )
}
