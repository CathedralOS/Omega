// Matches demanded published boundaries to unique selected compiler-intrinsic
// plan rows and their checked Terminal declarations.

use crate::CompilerIntrinsicPlanProvenance;
use build_providers::plans::ServiceSchema;
use diagnostics::Diagnostic;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
pub struct SelectedIntrinsicRow<'a> {
    pub requirement_identity: &'a str,
    pub plan_index: usize,
    pub row: &'a build_providers::plans::ProviderPlanRow,
    pub semantic_schema: &'a ServiceSchema,
    pub execution: Option<CompilerIntrinsicExecutionIdentity>,
    pub external_realization: Option<&'a str>,
}

pub fn visit_selected_intrinsics<'a, S: AsRef<str>>(
    selected: &'a build_providers::selections::SelectedProviderPlanFacts,
    provenance: impl ExactSizeIterator<Item = CompilerIntrinsicPlanProvenance<'a>>,
    demanded_boundaries: &[S],
    module: &terminal_psi::TerminalModule,
    mut visit: impl FnMut(
        &str,
        &SelectedIntrinsicRow<'a>,
        &terminal_psi::BoundaryMachineDeclaration,
        &terminal_psi::CheckedBoundaryCallable,
    ) -> Result<(), Diagnostic>,
) -> Result<(), Vec<Diagnostic>> {
    let boundaries = &module.interfaces.boundary_machines;
    let identities = &module.identities;
    let plans = selected.plans();
    if plans.len() != provenance.len() {
        return Err(
            vec![Diagnostic::error(
            "selected provider plans are not aligned with compiler-intrinsic settlement provenance",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)],
        );
    }
    let mut selected_rows = Vec::new();
    for (plan_index, (plan, retained)) in plans.iter().zip(provenance).enumerate() {
        if retained.plan != plan
            || retained.row_executions.len() != plan.rows.len()
            || plan.row_numeric_realizations.len() != plan.rows.len()
        {
            return Err(vec![Diagnostic::error(format!(
                "selected compiler-intrinsic plan `{}` has misaligned retained settlement provenance",
                plan.name,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid)]);
        }
        if demanded_boundaries.is_empty() {
            continue;
        }
        for ((row, execution), realization) in plan
            .rows
            .iter()
            .zip(retained.row_executions)
            .zip(&plan.row_numeric_realizations)
        {
            if matches!(
                row.binding,
                build_providers::plans::ProviderBinding::CompilerIntrinsic { .. }
            ) {
                selected_rows.push(SelectedIntrinsicRow {
                    requirement_identity: plan.identities.text(row.requirement_identity),
                    plan_index,
                    row,
                    semantic_schema: retained.semantic_schema,
                    execution: *execution,
                    external_realization: realization.as_deref(),
                });
            }
        }
    }
    if demanded_boundaries.is_empty() {
        return Ok(());
    }
    if selected_rows.len() > 1
        && !selected_rows
            .is_sorted_by(|left, right| left.requirement_identity <= right.requirement_identity)
    {
        selected_rows.sort_unstable_by(|left, right| {
            left.requirement_identity.cmp(right.requirement_identity)
        });
    }

    // Collapse duplicate boundary names to `None` so ambiguity fails closed
    // identically to the linear scan fallback.
    let boundary_index = (demanded_boundaries.len() > 1 && boundaries.len() > 8).then(|| {
        let mut raw: Vec<(&str, &terminal_psi::BoundaryMachineDeclaration)> = boundaries
            .iter()
            .filter_map(|boundary| {
                identities
                    .text(boundary.identity)
                    .map(|name| (name, boundary))
            })
            .collect();
        if raw.len() > 1 && !raw.is_sorted_by_key(|(name, _)| *name) {
            raw.sort_unstable_by_key(|(name, _)| *name);
        }
        let mut index: Vec<(&str, Option<&terminal_psi::BoundaryMachineDeclaration>)> =
            Vec::with_capacity(raw.len());
        for (name, boundary) in raw {
            match index.last_mut() {
                Some((last_name, slot)) if *last_name == name => *slot = None,
                _ => index.push((name, Some(boundary))),
            }
        }
        index
    });

    let mut diagnostics = Vec::new();
    for requirement in demanded_boundaries {
        let requirement = requirement.as_ref();
        let actual_requirement = selected.selected_requirement_identity(requirement);
        let first =
            selected_rows.partition_point(|row| row.requirement_identity < actual_requirement);
        let mut matched_row = None;
        let mut match_count = 0usize;
        for row in selected_rows[first..]
            .iter()
            .take_while(|row| row.requirement_identity == actual_requirement)
        {
            if selected.selected_row_matches_requirement(
                requirement,
                row.requirement_identity,
                plans[row.plan_index].report_fingerprint(),
            ) {
                matched_row = Some(row);
                match_count += 1;
            }
        }
        let Some(selected_row) = matched_row.filter(|_| match_count == 1) else {
            if match_count > 1 {
                diagnostics.push(Diagnostic::error(format!(
                    "Terminal boundary `{requirement}` resolves to {match_count} selected compiler-intrinsic rows",
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid));
            }
            continue;
        };
        let unique_boundary = if let Some(index) = &boundary_index {
            index
                .binary_search_by_key(&requirement, |(name, _)| *name)
                .ok()
                .and_then(|entry_position| index[entry_position].1)
        } else {
            let mut matching_boundaries = boundaries
                .iter()
                .filter(|boundary| identities.text(boundary.identity) == Some(requirement));
            match (matching_boundaries.next(), matching_boundaries.next()) {
                (Some(boundary), None) => Some(boundary),
                _ => None,
            }
        };
        let Some(boundary) = unique_boundary else {
            diagnostics.push(Diagnostic::error(format!(
                "compiler-builtin proposal for `{requirement}` does not rejoin one Terminal boundary"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid));
            continue;
        };
        let Some(callable) = boundary.declaration.as_ref() else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "compiler-builtin `{requirement}` has no checked callable declaration"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderCorrespondenceInvalid),
            );
            continue;
        };
        if let Err(error) = visit(requirement, selected_row, boundary, callable) {
            diagnostics.push(error);
        }
    }
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}
