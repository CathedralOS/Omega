/*
Receiving executable admission validates the whole-plan synchronous composition
graph across concrete provider selections:
1. Complete-graph acyclicity across every selected provider's realization
   inventory (`ProgramToProvider` calls) and synchronous `invokes` edges.
2. Reachable entry-ceiling coverage: every synchronous entry reachable through
   the selected providers' possible edges fits the calling requirement's
   published `invokes` ceiling.
Both checks rerun whenever a provider is replaced.
*/

use build_providers::plans::{ProviderBinding, ProviderPlan};
use service_surface::ServiceSynchronousInvocation;

/// One synchronous entry identity (`invokes` target) carried through composition.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct SynchronousEntryIdentity {
    /// Canonical application identity (or declaration path for authored rows).
    pub application: String,
    /// Authored trait declaration path when distinct from `application`.
    pub declaration: Option<String>,
    /// Owning package identity of the entry trait, when known.
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
}

impl SynchronousEntryIdentity {
    pub fn covered_by(&self, allowed: &[ServiceSynchronousInvocation]) -> bool {
        allowed.iter().any(|entry| match entry {
            ServiceSynchronousInvocation::Service(name) => {
                *name == self.application
                    || self
                        .declaration
                        .as_deref()
                        .is_some_and(|declaration| declaration == name)
            }
            ServiceSynchronousInvocation::Parameter(_)
            | ServiceSynchronousInvocation::ProjectedParameter { .. } => false,
        })
    }

    pub fn display_name(&self) -> &str {
        self.declaration.as_deref().unwrap_or(&self.application)
    }

    pub(crate) fn as_boundary_target(&self) -> SynchronousBoundaryTarget {
        match (&self.declaration, self.package) {
            (Some(declaration), package) => SynchronousBoundaryTarget::Application {
                declaration: declaration.clone(),
                package,
                application: Some(self.application.clone()),
            },
            (None, package) => SynchronousBoundaryTarget::Application {
                declaration: self.application.clone(),
                package,
                application: None,
            },
        }
    }
}

pub(crate) struct ProviderRowInvocationFacts {
    pub targets: Vec<SynchronousBoundaryTarget>,
    pub direct_entries: Vec<SynchronousEntryIdentity>,
}

pub(crate) enum SynchronousBoundaryTarget {
    Application {
        declaration: String,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        application: Option<String>,
    },
    Selected {
        plan: build_providers::plans::ProviderPlanDigest,
        requirement: Option<String>,
        label: String,
    },
}

impl SynchronousBoundaryTarget {
    fn matches_application(&self, target: &ProviderPlan) -> bool {
        let schema = &target.schema;
        match self {
            Self::Selected { .. } => false,
            Self::Application {
                declaration,
                package,
                application: Some(application),
            } => {
                let matches_application =
                    schema
                        .declaration
                        .receiver_applications
                        .iter()
                        .any(|receiver| {
                            schema.identity_text(receiver.application) == application
                                && (package.is_none()
                                    || receiver.trait_package_identity == *package)
                        });
                let matches_unparameterized =
                    schema
                        .declaration
                        .receiver_applications
                        .iter()
                        .any(|receiver| {
                            receiver.argument_identities.is_empty()
                                && receiver.lifetime_argument_identities.is_empty()
                                && schema.identity_text(receiver.trait_name) == declaration
                                && (package.is_none()
                                    || receiver.trait_package_identity == *package)
                        });
                matches_application || matches_unparameterized
            }
            Self::Application {
                declaration,
                package,
                application: None,
            } => {
                let matches = |name, owner| {
                    schema.identity_text(name) == declaration
                        && (package.is_none() || owner == *package)
                };
                matches(
                    schema.declaration.trait_name,
                    schema.declaration.trait_package_identity,
                ) || schema
                    .declaration
                    .receiver_applications
                    .iter()
                    .any(|receiver| matches(receiver.trait_name, receiver.trait_package_identity))
            }
        }
    }

    fn target_row(&self, target: &ProviderPlan) -> Option<usize> {
        let Self::Selected {
            requirement: Some(requirement),
            ..
        } = self
        else {
            return None;
        };
        let mut matching = target.rows.iter().enumerate().filter(|(_, row)| {
            target.identities.text(row.requirement_identity) == requirement
                || target.identities.text(row.declared_requirement_identity) == requirement
        });
        let (index, _) = matching.next()?;
        matching.next().is_none().then_some(index)
    }

    fn description(&self) -> &str {
        match self {
            Self::Application {
                declaration,
                application,
                ..
            } => application.as_deref().unwrap_or(declaration),
            Self::Selected { label, .. } => label,
        }
    }
}

struct RowComposition<'plan> {
    plan_index: usize,
    requirement: &'plan str,
    allowed_entries: &'plan [ServiceSynchronousInvocation],
    direct_entries: Vec<SynchronousEntryIdentity>,
    edges: Vec<(usize, Option<usize>)>,
}

pub(crate) fn validate_selected_synchronous_composition<'plan>(
    selected_plans: impl IntoIterator<Item = &'plan ProviderPlan>,
    precomputed_digests: Option<&[build_providers::plans::ProviderPlanDigest]>,
    mut checked_row_facts: impl FnMut(
        &ProviderPlan,
        &build_providers::plans::ProviderPlanRow,
    )
        -> Result<ProviderRowInvocationFacts, diagnostics::Diagnostic>,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    let selected = exact_selected_synchronous_plans(selected_plans)?;
    let mut plans_by_digest: Option<Vec<(build_providers::plans::ProviderPlanDigest, usize)>> =
        None;
    let mut plan_edges = vec![Vec::<usize>::new(); selected.len()];
    let mut rows_by_plan: Vec<Vec<RowComposition<'plan>>> =
        selected.iter().map(|_| Vec::new()).collect();
    let mut diagnostics = Vec::new();
    for (source_index, source) in selected.iter().enumerate() {
        let invalid_applications = if source.rows.len() <= 1 {
            source
                .rows
                .first()
                .is_some_and(|row| source.identities.text(row.requirement_identity).is_empty())
        } else {
            let mut applications = source
                .rows
                .iter()
                .map(|row| row.requirement_identity)
                .collect::<Vec<_>>();
            applications.sort_unstable();
            applications.windows(2).any(|pair| pair[0] == pair[1])
                || applications
                    .iter()
                    .any(|identity| source.identities.text(*identity).is_empty())
        };
        if invalid_applications {
            diagnostics.push(diagnostics::Diagnostic::error(format!(
                "ProviderPlan `{}` synchronous rows have absent or repeated selected applications",
                source.name
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid));
            continue;
        }
        for binding in &source.rows {
            let mut first_method = None;
            let mut method_count = 0usize;
            for method in &source.schema.declaration.methods {
                if source
                    .schema
                    .row_binds_method(binding, method, &source.identities)
                {
                    if first_method.is_none() {
                        first_method = Some(method);
                    }
                    method_count += 1;
                }
            }
            let Some(method) = first_method.filter(|_| method_count == 1) else {
                diagnostics.push(
                    diagnostics::Diagnostic::error(format!(
                        "ProviderPlan `{}` synchronous row `{}` binds {} exact schema methods",
                        source.name, binding.method, method_count,
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid),
                );
                continue;
            };
            if let Err(reason) = ServiceSynchronousInvocation::validate_entries(
                &method.synchronous_invocations,
                method.parameter_count,
            ) {
                diagnostics.push(
                    diagnostics::Diagnostic::error(format!(
                        "ProviderPlan `{}` exact overload `{}`: {reason}",
                        source.name,
                        source.schema.identity_text(method.requirement_identity),
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid),
                );
                continue;
            }
            // The iteration already names the selected call. Several closed
            // calls can share this declared method without sharing a binding.
            let row = binding;
            let facts = match &row.binding {
                ProviderBinding::CheckedAdapter { .. } => checked_row_facts(source, row),
                _ => exact_authored_invocations(source, method).map(|entries| {
                    let targets = entries
                        .iter()
                        .map(|declaration| SynchronousBoundaryTarget::Application {
                            declaration: declaration.clone(),
                            package: None,
                            application: None,
                        })
                        .collect();
                    let direct_entries = entries
                        .into_iter()
                        .map(|application| SynchronousEntryIdentity {
                            application,
                            declaration: None,
                            package: None,
                        })
                        .collect();
                    ProviderRowInvocationFacts {
                        targets,
                        direct_entries,
                    }
                }),
            };
            let facts = match facts {
                Ok(facts) => facts,
                Err(diagnostic) => {
                    diagnostics.push(diagnostic);
                    continue;
                }
            };
            let mut row_edges = Vec::new();
            for invoked in facts.targets {
                let mut first_match: Option<(usize, &ProviderPlan)> = None;
                let mut match_count = 0usize;
                match &invoked {
                    SynchronousBoundaryTarget::Selected { plan, .. } => {
                        let index = plans_by_digest.get_or_insert_with(|| {
                            let mut entries = match precomputed_digests {
                                Some(digests) if digests.len() == selected.len() => digests
                                    .iter()
                                    .copied()
                                    .enumerate()
                                    .map(|(i, digest)| (digest, i))
                                    .collect::<Vec<_>>(),
                                _ => selected
                                    .iter()
                                    .enumerate()
                                    .map(|(i, target)| (target.identity_digest(), i))
                                    .collect::<Vec<_>>(),
                            };
                            entries.sort_unstable_by_key(|(digest, _)| *digest.as_bytes());
                            entries
                        });
                        let first = index
                            .partition_point(|(digest, _)| digest.as_bytes() < plan.as_bytes());
                        for &(_, target_index) in index[first..]
                            .iter()
                            .take_while(|(digest, _)| digest == plan)
                        {
                            if first_match.is_none() {
                                first_match = Some((target_index, selected[target_index]));
                            }
                            match_count += 1;
                        }
                    }
                    SynchronousBoundaryTarget::Application { .. } => {
                        for (index, &target) in selected.iter().enumerate() {
                            if invoked.matches_application(target) {
                                if first_match.is_none() {
                                    first_match = Some((index, target));
                                }
                                match_count += 1;
                            }
                        }
                    }
                }
                match (match_count, first_match) {
                    (0, _) => {}
                    (1, Some((target_index, target_plan))) => {
                        if !plan_edges[source_index].contains(&target_index) {
                            plan_edges[source_index].push(target_index);
                        }
                        let edge = (target_index, invoked.target_row(target_plan));
                        if !row_edges.contains(&edge) {
                            row_edges.push(edge);
                        }
                    }
                    _ => diagnostics.push(diagnostics::Diagnostic::error(format!(
                        "selected synchronous invocation `{}` from `{}::{}` is ambiguous across {} package-qualified boundary slots",
                        invoked.description(),
                        source.schema.identity_text(source.schema.declaration.trait_name),
                        method.name,
                        match_count,
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid)),
                }
            }
            rows_by_plan[source_index].push(RowComposition {
                plan_index: source_index,
                requirement: source.schema.identity_text(method.requirement_identity),
                allowed_entries: &method.synchronous_invocations,
                direct_entries: facts.direct_entries,
                edges: row_edges,
            });
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }

    // Check 1: the complete realized graph of possible edges (realization
    // inventories and synchronous `invokes` edges combined) must be acyclic.
    let mut color = vec![0u8; selected.len()];
    let mut path = Vec::new();
    for start in 0..selected.len() {
        if color[start] == 0
            && let Some(cycle) = synchronous_cycle_from(start, &plan_edges, &mut color, &mut path)
        {
            let names = cycle
                .iter()
                .map(|index| {
                    selected[*index]
                        .schema
                        .identity_text(selected[*index].schema.declaration.trait_name)
                })
                .chain(std::iter::once(selected[cycle[0]].schema.identity_text(
                    selected[cycle[0]].schema.declaration.trait_name,
                )))
                .collect::<Vec<_>>()
                .join(" -> ");
            return Err(vec![diagnostics::Diagnostic::error(format!(
                "selected providers realize a cyclic synchronous `invokes` graph: {names}; break one edge with a mailbox, queue, scheduler handoff, or other new activation",
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid)]);
        }
    }

    // Check 2: every synchronous entry reachable through the selected providers'
    // possible edges must fit the calling requirement's `invokes` ceiling.
    let mut plan_offsets = Vec::with_capacity(rows_by_plan.len());
    let mut total_rows = 0usize;
    for rows in &rows_by_plan {
        plan_offsets.push(total_rows);
        total_rows += rows.len();
    }
    let mut visited_gen = vec![0u32; total_rows];
    let mut current_gen = 0u32;
    let mut stack = Vec::new();
    let mut uncovered: Vec<&SynchronousEntryIdentity> = Vec::new();
    for (plan_index, rows) in rows_by_plan.iter().enumerate() {
        for (row_index, row) in rows.iter().enumerate() {
            if row.edges.is_empty() {
                if row.direct_entries.is_empty() {
                    continue;
                }
                uncovered.clear();
                for entry in &row.direct_entries {
                    if !entry.covered_by(row.allowed_entries) {
                        uncovered.push(entry);
                    }
                }
                if uncovered.is_empty() {
                    continue;
                }
                if uncovered.len() > 1 {
                    uncovered.sort_unstable();
                    uncovered.dedup();
                }
                for entry in &uncovered {
                    diagnostics.push(diagnostics::Diagnostic::error(format!(
                        "selected provider `{}` for `{}` reaches synchronous entry `{}`, which exceeds the requirement's `invokes` ceiling",
                        selected[row.plan_index].name,
                        row.requirement,
                        entry.display_name(),
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid));
                }
                continue;
            }
            current_gen = current_gen.wrapping_add(1);
            if current_gen == 0 {
                visited_gen.fill(0);
                current_gen = 1;
            }
            collect_uncovered_reachable_entries(
                &rows_by_plan,
                &plan_offsets,
                &mut visited_gen,
                current_gen,
                &mut stack,
                plan_index,
                row_index,
                row.allowed_entries,
                &mut uncovered,
            );
            for entry in &uncovered {
                diagnostics.push(diagnostics::Diagnostic::error(format!(
                    "selected provider `{}` for `{}` reaches synchronous entry `{}`, which exceeds the requirement's `invokes` ceiling",
                    selected[row.plan_index].name,
                    row.requirement,
                    entry.display_name(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid));
            }
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn collect_uncovered_reachable_entries<'a>(
    rows_by_plan: &'a [Vec<RowComposition<'_>>],
    plan_offsets: &[usize],
    visited_gen: &mut [u32],
    current_gen: u32,
    stack: &mut Vec<(usize, usize)>,
    start_plan: usize,
    start_row: usize,
    allowed_entries: &[ServiceSynchronousInvocation],
    uncovered: &mut Vec<&'a SynchronousEntryIdentity>,
) {
    uncovered.clear();
    stack.clear();
    stack.push((start_plan, start_row));
    while let Some((plan_index, row_index)) = stack.pop() {
        let Some(rows) = rows_by_plan.get(plan_index) else {
            continue;
        };
        let Some(row) = rows.get(row_index) else {
            continue;
        };
        let flat_index = plan_offsets[plan_index] + row_index;
        if visited_gen[flat_index] == current_gen {
            continue;
        }
        visited_gen[flat_index] = current_gen;
        for entry in &row.direct_entries {
            if !entry.covered_by(allowed_entries) {
                uncovered.push(entry);
            }
        }
        for &(target_plan, target_row) in &row.edges {
            match target_row {
                Some(row_index) => stack.push((target_plan, row_index)),
                None => {
                    if let Some(rows) = rows_by_plan.get(target_plan) {
                        for row_index in 0..rows.len() {
                            stack.push((target_plan, row_index));
                        }
                    }
                }
            }
        }
    }
    if uncovered.len() > 1 {
        uncovered.sort_unstable();
        uncovered.dedup();
    }
}

fn exact_selected_synchronous_plans<'plan>(
    selected_plans: impl IntoIterator<Item = &'plan ProviderPlan>,
) -> Result<Vec<&'plan ProviderPlan>, Vec<diagnostics::Diagnostic>> {
    let input: Vec<&'plan ProviderPlan> = selected_plans.into_iter().collect();
    let mut selected = Vec::with_capacity(input.len());
    let mut diagnostics = Vec::new();
    let duplicate_plan = if input.len() > 16 {
        let mut by_ptr: Vec<(usize, usize)> = input
            .iter()
            .enumerate()
            .filter(|(_, plan)| !plan.name.is_empty())
            .map(|(index, plan)| ((*plan as *const ProviderPlan) as usize, index))
            .collect();
        by_ptr.sort_unstable();
        let mut is_dup = vec![false; input.len()];
        for window in by_ptr.windows(2) {
            if window[0].0 == window[1].0 {
                is_dup[window[1].1] = true;
            }
        }
        Some(is_dup)
    } else {
        None
    };
    let mut seen_plans: Vec<*const ProviderPlan> = if duplicate_plan.is_none() {
        Vec::with_capacity(input.len())
    } else {
        Vec::new()
    };
    for (index, plan) in input.into_iter().enumerate() {
        if plan.name.is_empty() {
            diagnostics.push(
                diagnostics::Diagnostic::error(
                    "selected synchronous-invocation ProviderPlan name is empty",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid),
            );
            continue;
        }
        let repeated = if let Some(ref is_dup) = duplicate_plan {
            is_dup[index]
        } else {
            let ptr = plan as *const ProviderPlan;
            if seen_plans.contains(&ptr) {
                true
            } else {
                seen_plans.push(ptr);
                false
            }
        };
        if repeated {
            diagnostics.push(
                diagnostics::Diagnostic::error(format!(
                    "selected synchronous-invocation ProviderPlan `{}` is listed more than once",
                    plan.name,
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid),
            );
            continue;
        }
        selected.push(plan);
    }

    let mut seen_schemas = Vec::new();
    for plan in &selected {
        if plan
            .schema
            .identity_text(plan.schema.declaration.trait_name)
            .is_empty()
        {
            diagnostics.push(diagnostics::Diagnostic::error(format!(
                "selected synchronous-invocation ProviderPlan `{}` has an empty exact schema identity",
                plan.name,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid));
            continue;
        }
        let schema_identity = plan.schema.selection_slot_identity();
        if seen_schemas.contains(&schema_identity) {
            diagnostics.push(diagnostics::Diagnostic::error(format!(
                "selected synchronous-invocation schema `{}` is realized by more than one selected ProviderPlan",
                plan.schema.identity_text(plan.schema.declaration.trait_name),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid));
            continue;
        }
        seen_schemas.push(schema_identity);
    }

    if diagnostics.is_empty() {
        Ok(selected)
    } else {
        Err(diagnostics)
    }
}

fn synchronous_cycle_from(
    node: usize,
    edges: &[Vec<usize>],
    color: &mut [u8],
    path: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    color[node] = 1;
    path.push(node);
    for target in &edges[node] {
        if color[*target] == 0 {
            if let Some(cycle) = synchronous_cycle_from(*target, edges, color, path) {
                return Some(cycle);
            }
        } else if color[*target] == 1 {
            let start = path.iter().position(|member| member == target)?;
            return Some(path[start..].to_vec());
        }
    }
    path.pop();
    color[node] = 2;
    None
}

fn exact_authored_invocations(
    plan: &ProviderPlan,
    method: &build_providers::plans::ServiceMethod,
) -> Result<Vec<String>, diagnostics::Diagnostic> {
    method
        .synchronous_invocations
        .iter()
        .map(|entry| match entry {
            ServiceSynchronousInvocation::Service(name) => Ok(name.clone()),
            ServiceSynchronousInvocation::ProjectedParameter { parameter, path } => Err(diagnostics::Diagnostic::error(format!(
                "ProviderPlan `{}` exact overload `{}` has no checked invocation target for parameter {parameter}{}",
                plan.name, plan.schema.identity_text(method.requirement_identity), semantic_vocabulary::display_invocation_path(path),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid)),
            ServiceSynchronousInvocation::Parameter(position) => Err(diagnostics::Diagnostic::error(format!(
                "ProviderPlan `{}` exact overload `{}` has no checked invocation target for callable parameter {position}",
                plan.name,
                plan.schema.identity_text(method.requirement_identity),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid)),
        })
        .collect()
}
