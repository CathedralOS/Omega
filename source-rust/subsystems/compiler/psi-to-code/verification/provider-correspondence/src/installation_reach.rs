// Resolves transitive installation-bound service reach across the entire
// selected provider closure (including pending plans) before treating checked
// reach bounds as concrete.

use build_providers::selections::InstallationReachResolution;
use diagnostics::Diagnostic;
use terminal_psi::{TerminalIdentityTable, TerminalIdentityTableBuilder};

use std::sync::Arc;

pub struct InstallationReachRow {
    pub requirement_identity: Arc<str>,
    pub provider_plan_report_identity: u64,
    pub provider_name: Arc<str>,
    pub realization_name: Arc<str>,
    pub upper_bound: Vec<Arc<str>>, // Conservative checked ceiling retained for comparison.
    pub concrete_reach: Vec<Arc<str>>, // Starts as fixed local reach; replaced with the resolved closure.
    pub dependencies: Vec<Arc<str>>,   // Unresolved installation-bound requirement identities.
}

fn publisher_index(rows: &[InstallationReachRow]) -> Vec<usize> {
    if rows.iter().all(|row| row.dependencies.is_empty()) {
        return Vec::new();
    }
    let key = |position: usize| {
        let row = &rows[position];
        (
            row.requirement_identity.as_ref(),
            row.provider_plan_report_identity,
        )
    };
    let mut positions: Vec<_> = (0..rows.len()).collect();
    if positions.len() > 1 && !positions.windows(2).all(|pair| key(pair[0]) < key(pair[1])) {
        if !positions.is_sorted_by_key(|&position| (key(position), position)) {
            // Position breaks ties so the first row wins without a stable sort buffer.
            positions.sort_unstable_by_key(|&position| (key(position), position));
        }
        positions.dedup_by_key(|position| key(*position));
    }
    positions
}

fn dependency_target(
    rows: &[InstallationReachRow],
    publishers: &[usize],
    requirement: &str,
    owner_plan: u64,
) -> Option<usize> {
    let first = publishers
        .partition_point(|&position| rows[position].requirement_identity.as_ref() < requirement);
    let (&position, others) = publishers[first..].split_first()?;
    let publisher = &rows[position];
    if publisher.requirement_identity.as_ref() != requirement {
        return None;
    }
    // A single plan can satisfy any owner. Competing plans require an exact match.
    if publisher.provider_plan_report_identity == owner_plan
        || others
            .first()
            .is_none_or(|&next| rows[next].requirement_identity.as_ref() != requirement)
    {
        return Some(position);
    }
    others
        .binary_search_by_key(&(requirement, owner_plan), |&candidate| {
            let row = &rows[candidate];
            (
                row.requirement_identity.as_ref(),
                row.provider_plan_report_identity,
            )
        })
        .ok()
        .map(|index| others[index])
}

pub fn resolve_installation_reach(
    mut rows: Vec<InstallationReachRow>,
) -> Result<(Vec<InstallationReachResolution>, TerminalIdentityTable), Vec<Diagnostic>> {
    use graphs::reach::{ReachResolutionError, ReachRow, resolve};
    if rows.is_empty() {
        return Ok((Vec::new(), TerminalIdentityTableBuilder::default().build()));
    }
    let inputs = {
        let publishers = publisher_index(&rows);
        let mut inputs = Vec::with_capacity(rows.len());
        for position in 0..rows.len() {
            let row = &rows[position];
            let dependencies = row
                .dependencies
                .iter()
                .map(|requirement| {
                    dependency_target(
                        &rows,
                        &publishers,
                        requirement,
                        row.provider_plan_report_identity,
                    )
                })
                .collect();
            inputs.push(ReachRow {
                fixed: std::mem::take(&mut rows[position].concrete_reach),
                dependencies,
            });
        }
        inputs
    };
    let resolved = resolve(inputs).map_err(|error| match error {
        ReachResolutionError::Unresolved(pending) => pending.into_iter().map(|(position, count)| {
            let row = &rows[position];
            Diagnostic::error(format!(
                "selected provider row `{}` realization `{}` of provider `{}` retains {} unresolved installation-bound requirement(s); its checked reach is a conservative bound, not a resolved row",
                row.requirement_identity, row.realization_name, row.provider_name, count,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)
        }).collect(),
        ReachResolutionError::InvalidDependency { row, dependency } => vec![Diagnostic::error(format!(
            "installation reach row {row} has invalid dependency {dependency}",
        )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)],
    })?;
    let mut identities = TerminalIdentityTableBuilder::default();
    let resolutions = rows
        .into_iter()
        .zip(resolved)
        .map(|(mut row, resolved)| {
            row.concrete_reach = resolved;
            completed_row(row, &mut identities)
        })
        .collect();
    Ok((resolutions, identities.build()))
}

fn completed_row(
    row: InstallationReachRow,
    identities: &mut TerminalIdentityTableBuilder,
) -> InstallationReachResolution {
    InstallationReachResolution {
        requirement_identity: identities.intern(&row.requirement_identity),
        provider_plan_report_identity: row.provider_plan_report_identity,
        upper_bound: row
            .upper_bound
            .into_iter()
            .map(|item| item.as_ref().to_owned())
            .collect(),
        resolved_row: row
            .concrete_reach
            .into_iter()
            .map(|item| item.as_ref().to_owned())
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(
        requirement: &str,
        plan: u64,
        fixed: &[&str],
        dependencies: &[&str],
    ) -> InstallationReachRow {
        InstallationReachRow {
            requirement_identity: requirement.into(),
            provider_plan_report_identity: plan,
            provider_name: format!("provider-{plan}").into(),
            realization_name: "checked".into(),
            upper_bound: vec!["X".into(), "Y".into()],
            concrete_reach: fixed.iter().map(|name| (*name).into()).collect(),
            dependencies: dependencies.iter().map(|name| (*name).into()).collect(),
        }
    }

    #[test]
    fn the_owning_plan_wins_over_other_publishers() {
        let (resolved, _) = resolve_installation_reach(vec![
            row("A", 1, &[], &["B"]),
            row("B", 1, &["X"], &[]),
            row("B", 2, &["Y"], &[]),
        ])
        .unwrap();
        assert_eq!(resolved[0].resolved_row, ["X"]);
    }

    #[test]
    fn descending_requirements_resolve_the_last_input_row() {
        let mut rows: Vec<_> = (1..=64)
            .rev()
            .map(|requirement| row(&format!("{requirement:02}"), 2, &[], &[]))
            .collect();
        rows[0] = row("64", 1, &[], &["01"]);
        rows[63] = row("01", 2, &["X"], &[]);
        let (resolved, _) = resolve_installation_reach(rows).unwrap();
        assert_eq!(resolved[0].resolved_row, ["X"]);
    }

    #[test]
    fn duplicate_publishers_keep_the_first_row_for_own_and_foreign_plans() {
        let (resolved, _) = resolve_installation_reach(vec![
            row("B", 0, &["X"], &[]),
            row("A", 0, &[], &["B"]),
            row("B", 0, &["Y"], &[]),
            row("C", 3, &[], &["B"]),
        ])
        .unwrap();
        assert_eq!(resolved[1].resolved_row, ["X"]);
        assert_eq!(resolved[3].resolved_row, ["X"]);
    }

    #[test]
    fn later_owner_wins_but_a_third_plan_cannot_choose_between_publishers() {
        let (resolved, _) = resolve_installation_reach(vec![
            row("B", 3, &["X"], &[]),
            row("B", 1, &["Y"], &[]),
            row("A", 3, &[], &["B"]),
        ])
        .unwrap();
        assert_eq!(resolved[2].resolved_row, ["X"]);
        assert!(
            resolve_installation_reach(vec![
                row("B", 3, &["X"], &[]),
                row("B", 1, &["Y"], &[]),
                row("A", 2, &[], &["B"]),
            ])
            .is_err()
        );
    }

    #[test]
    fn foreign_children_require_one_publisher_across_the_whole_closure() {
        let (resolved, _) =
            resolve_installation_reach(vec![row("A", 1, &[], &["B"]), row("B", 2, &["X"], &[])])
                .unwrap();
        assert_eq!(resolved[0].resolved_row, ["X"]);
        // The competing plan is still waiting: readiness cannot grant
        // authority to the first publisher that happened to finish.
        let result = resolve_installation_reach(vec![
            row("A", 1, &[], &["B"]),
            row("B", 2, &["X"], &[]),
            row("B", 3, &[], &["missing"]),
        ]);
        assert!(matches!(result, Err(pending) if pending.len() == 2));
    }
}
