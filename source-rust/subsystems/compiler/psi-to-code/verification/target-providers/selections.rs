// Projects selected provider plans onto canonical Terminal candidate rows, checked adapter headers, and specialized requirement closures.

use build_providers::plans::ProviderPlan;

use crate::selected_plan_target;

pub fn selected_checked_adapter_header<'module>(
    plan: &build_providers::plans::ProviderPlan,
    row: &build_providers::plans::ProviderPlanRow,
    module: &'module terminal_psi::TerminalModule,
) -> Result<&'module terminal_psi::ProofCallableHeader, String> {
    let build_providers::plans::ProviderBinding::CheckedAdapter {
        machine_identity,
        machine_package_identity,
    } = &row.binding
    else {
        return Err("selected row is not a checked adapter".into());
    };
    if *machine_package_identity != plan.origin_package_identity {
        return Err("checked adapter differs from its retained package identity".into());
    }
    let callable = plan.identity_text(*machine_identity);
    if callable.is_empty() {
        return Err("checked adapter has no complete callable identity".into());
    }
    let _ = selected_plan_target(plan)?;
    let mut matches = module
        .scalars
        .scalar_applications
        .proof_scope
        .callable_headers
        .iter()
        .map(|(_, header)| header)
        .filter(|header| {
            header.product_eligible
                && header.package == *machine_package_identity
                && header
                    .callable
                    .as_ref()
                    .is_ok_and(|identity| module.identities.text(*identity) == Some(callable))
        });
    let header = matches.next().ok_or_else(|| {
        format!("checked adapter `{callable}` has no exact canonical declaration header")
    })?;
    if matches.next().is_some() {
        return Err(format!(
            "checked adapter `{callable}` has multiple exact canonical declaration headers"
        ));
    }
    Ok(header)
}

pub struct SelectedCheckedInvocationRow<'plan, 'module> {
    pub plan: &'plan build_providers::plans::ProviderPlan,
    pub row: &'plan build_providers::plans::ProviderPlanRow,
    pub candidates: Vec<SelectedCheckedInvocationCandidate<'module>>,
}

/// The exact selected application and the callable header authenticated
/// against that candidate.
pub struct SelectedCheckedInvocationCandidate<'module> {
    pub conformance: &'module terminal_psi::ProviderCandidateConformance,
    pub header: &'module terminal_psi::ProofCallableHeader,
}

/// Rows follow the input plan and binding order. Only checked adapters
/// contribute rows.
pub fn selected_checked_invocation_rows<'plan, 'module>(
    plans: &'plan [ProviderPlan],
    module: &'module terminal_psi::TerminalModule,
) -> Result<Vec<SelectedCheckedInvocationRow<'plan, 'module>>, String> {
    let scope = &module.scalars.scalar_applications.proof_scope;
    let selected_candidates = selected_checked_candidates(plans, module)?;
    let total_candidates: usize = selected_candidates
        .iter()
        .map(|entry| entry.candidates.len())
        .sum();
    let headers_by_declaration: Option<
        Vec<(
            terminal_psi::ProofDeclarationId,
            &terminal_psi::ProofCallableHeader,
        )>,
    > = if total_candidates > 1 && scope.callable_headers.len() > 1 {
        let mut index = scope
            .callable_headers
            .iter()
            .map(|(_, header)| (header.declaration, header))
            .collect::<Vec<_>>();
        if index.len() > 1 && !index.is_sorted_by_key(|(declaration, _)| *declaration) {
            index.sort_unstable_by_key(|(declaration, _)| *declaration);
        }
        Some(index)
    } else {
        None
    };
    let mut rows = Vec::with_capacity(selected_candidates.len());
    for selected in selected_candidates {
        let plan = selected.selected;
        let build_providers::plans::ProviderBinding::CheckedAdapter {
            machine_package_identity,
            ..
        } = &selected.row.binding
        else {
            return Err("canonical checked invocation row lost its adapter binding".into());
        };
        if *machine_package_identity != plan.origin_package_identity {
            return Err("checked adapter differs from its retained package identity".into());
        }
        let _ = selected_plan_target(plan)?;
        let mut candidates = Vec::with_capacity(selected.candidates.len());
        for candidate in selected.candidates {
            let callable = terminal_psi::TargetMachineCallable::Machine(candidate.candidate);
            let declaration = scope.callable_declaration(callable).ok_or_else(|| {
                "checked invocation candidate has no canonical proof declaration".to_owned()
            })?;
            let header = if let Some(index) = &headers_by_declaration {
                let first = index.partition_point(|(entry_decl, _)| *entry_decl < declaration);
                let mut matches = index[first..]
                    .iter()
                    .take_while(|(entry_decl, _)| *entry_decl == declaration)
                    .map(|(_, header)| *header);
                let header = matches.next().ok_or_else(|| {
                    "checked invocation candidate has no canonical callable header".to_owned()
                })?;
                if matches.next().is_some() {
                    return Err(
                        "checked invocation candidate has duplicate callable headers".into(),
                    );
                }
                header
            } else {
                let mut matches = scope
                    .callable_headers
                    .iter()
                    .map(|(_, header)| header)
                    .filter(|header| header.declaration == declaration);
                let header = matches.next().ok_or_else(|| {
                    "checked invocation candidate has no canonical callable header".to_owned()
                })?;
                if matches.next().is_some() {
                    return Err(
                        "checked invocation candidate has duplicate callable headers".into(),
                    );
                }
                header
            };
            // Toolchain-supplied bodies carry no user package key; allow `None`
            // only when declaration custody is explicitly `Toolchain` or `ToolchainContract`.
            let package_matches = header.package == *machine_package_identity
                || (header.package.is_none()
                    && header.compiler_evaluation.as_ref().is_ok_and(|eval| {
                        matches!(
                            eval.custody,
                            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain
                                | semantic_vocabulary::compiler_evaluation::DeclarationCustody::ToolchainContract
                        )
                    }));
            if !header.product_eligible
                || !header.supplies_checked_body
                || !package_matches
                || !header
                    .callable
                    .as_ref()
                    .is_ok_and(|identity| *identity == candidate.candidate_identity)
            {
                return Err("checked invocation candidate header differs from its selected body, package or target".into());
            }
            candidates.push(SelectedCheckedInvocationCandidate {
                conformance: candidate,
                header,
            });
        }
        rows.push(SelectedCheckedInvocationRow {
            plan,
            row: selected.row,
            candidates,
        });
    }
    Ok(rows)
}

/// Callers validate `plans` as one selection before asking for its roster.
pub(crate) fn checked_candidate_roster(
    plans: &[ProviderPlan],
    module: &terminal_psi::TerminalModule,
) -> Result<Vec<psi_provider_selections::ProviderInstallationSelection>, String> {
    let mut selections = Vec::new();
    for matched in selected_checked_candidates(plans, module)? {
        if matched.candidates.is_empty() {
            return Err(format!(
                "selected provider requirement `{}` has no emitted exact declaration candidate",
                matched
                    .selected
                    .identity_text(matched.row.requirement_identity),
            ));
        }
        selections.extend(matched.installations());
    }
    if selections.len() > 1 {
        if !selections.is_sorted() {
            selections.sort_unstable();
        }
        selections.dedup();
    }
    Ok(selections)
}

pub fn close_checked_provider_specializations(
    selected: build_providers::selections::SelectedProviderPlanFacts,
    module: &terminal_psi::TerminalModule,
) -> Result<build_providers::selections::SelectedProviderPlanFacts, String> {
    let selected = selected.without_checked_specializations();
    let mut rows = selected.specialized_requirement_rows().to_vec();
    let mut identities = None;
    for matched in selected_checked_candidates(selected.plans(), module)? {
        let plan = matched.selected;
        for candidate in matched.candidates {
            let text = |identity| {
                module
                    .identities
                    .text(identity)
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| {
                        "canonical provider association has an empty callable identity".to_owned()
                    })
            };
            let requirement = text(candidate.requirement_identity)?;
            let template = plan.identities.text(matched.row.requirement_identity);
            if requirement == template
                && candidate.candidate_identity == candidate.source_candidate_identity
            {
                continue;
            }
            let table =
                identities.get_or_insert_with(|| selected.identities().clone().into_builder());
            rows.push(
                build_providers::selections::SelectedRequirementSpecialization {
                    provider_plan_report_identity: plan.report_fingerprint(),
                    selected_requirement_identity: table.intern(template),
                    selected_machine_identity: table
                        .intern(text(candidate.source_candidate_identity)?),
                    requirement_identity: table.intern(requirement),
                    machine_identity: table.intern(text(candidate.candidate_identity)?),
                },
            );
        }
    }
    if let Some(identities) = identities {
        selected.with_specialized_requirement_rows(rows, &identities.build())
    } else {
        let existing = selected.identities().clone();
        selected.with_specialized_requirement_rows(rows, &existing)
    }
}

pub(crate) struct SelectedCheckedCandidate<'plan, 'terminal> {
    pub(crate) selected: &'plan ProviderPlan,
    pub(crate) row: &'plan build_providers::plans::ProviderPlanRow,
    owner: &'plan str, // Non-empty `provider_declaration` selecting these candidates.
    pub(crate) candidates: Vec<&'terminal terminal_psi::ProviderCandidateConformance>,
}

impl SelectedCheckedCandidate<'_, '_> {
    pub(crate) fn installations(
        &self,
    ) -> impl Iterator<Item = psi_provider_selections::ProviderInstallationSelection> + '_ {
        self.candidates.iter().map(|candidate| {
            psi_provider_selections::ProviderInstallationSelection {
                boundary: candidate.boundary,
                candidate: candidate.candidate,
                provider_identity: self.selected.provider_type.as_ref().into(),
                provider_declaration: self.owner.into(),
            }
        })
    }
}

pub(crate) fn selected_checked_candidates<'plan, 'terminal>(
    plans: &'plan [ProviderPlan],
    module: &'terminal terminal_psi::TerminalModule,
) -> Result<Vec<SelectedCheckedCandidate<'plan, 'terminal>>, String> {
    selected_checked_candidates_for(plans.iter(), module)
}

pub(crate) fn selected_checked_candidates_for<'plan, 'terminal>(
    plans: impl IntoIterator<Item = &'plan ProviderPlan>,
    module: &'terminal terminal_psi::TerminalModule,
) -> Result<Vec<SelectedCheckedCandidate<'plan, 'terminal>>, String> {
    let mut selections = Vec::new();
    for selected in plans {
        let plan = selected;
        if !plan.rows.iter().any(|row| {
            matches!(
                row.binding,
                build_providers::plans::ProviderBinding::CheckedAdapter { .. }
            )
        }) {
            continue;
        }
        let owner = selected
            .provider_declaration
            .as_deref()
            .filter(|owner| !owner.is_empty())
            .ok_or("checked provider plan has no exact selecting declaration")?;
        for projected in selected_provider_candidate_rows(plan, module)? {
            selections.push(SelectedCheckedCandidate {
                selected,
                row: projected.row,
                owner,
                candidates: projected
                    .candidate_positions
                    .into_iter()
                    .map(|position| &module.interfaces.provider_candidates[position])
                    .collect(),
            });
        }
    }
    Ok(selections)
}

pub struct SelectedProviderCandidateRow<'plan> {
    pub row: &'plan build_providers::plans::ProviderPlanRow,
    pub candidate_positions: Vec<usize>,
}

pub fn selected_provider_candidate_rows<'plan>(
    plan: &'plan build_providers::plans::ProviderPlan,
    module: &terminal_psi::TerminalModule,
) -> Result<Vec<SelectedProviderCandidateRow<'plan>>, String> {
    use terminal_semantics::provider_candidates::{
        CheckedProviderQuery, CheckedProviderRow, selected_candidate_positions,
    };
    let owner = plan
        .provider_declaration
        .as_deref()
        .filter(|owner| !owner.is_empty())
        .ok_or("checked provider plan has no exact selecting declaration")?;
    let mut rows = Vec::with_capacity(plan.rows.len());
    let mut query_rows = Vec::with_capacity(plan.rows.len());
    for row in &plan.rows {
        let build_providers::plans::ProviderBinding::CheckedAdapter {
            machine_identity,
            machine_package_identity,
        } = row.binding
        else {
            continue;
        };
        rows.push(row);
        query_rows.push(CheckedProviderRow {
            requirement: plan.identity_text(row.requirement_identity),
            declared_requirement: plan.identity_text(row.declared_requirement_identity),
            machine: plan.identity_text(machine_identity),
            machine_package: machine_package_identity,
        });
    }
    let positions = selected_candidate_positions(
        CheckedProviderQuery {
            name: &plan.name,
            declaration: owner,
            provider: &plan.provider_type,
            surface: &plan.schema.declaration,
            rows: &query_rows,
        },
        module,
    )?;
    Ok(rows
        .into_iter()
        .zip(positions)
        .map(|(row, candidate_positions)| SelectedProviderCandidateRow {
            row,
            candidate_positions,
        })
        .collect())
}
