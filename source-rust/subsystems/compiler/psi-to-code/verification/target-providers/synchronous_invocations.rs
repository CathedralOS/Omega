// Validates whole-plan synchronous composition across concrete provider selections for complete-graph acyclicity and reachable `invokes` entry ceilings.

use build_providers::plans::{ProviderBinding, ProviderPlan};
use service_surface::ServiceSynchronousInvocation;

/// One synchronous entry identity (`invokes` target) carried through composition.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct SynchronousEntryIdentity {
    /// Canonical application identity (or declaration path for authored rows).
    pub application: std::sync::Arc<str>,
    /// Authored trait declaration path when distinct from `application`.
    pub declaration: Option<std::sync::Arc<str>>,
    /// Owning package identity of the entry trait, when known.
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
}

impl SynchronousEntryIdentity {
    pub fn covered_by(&self, allowed: &[ServiceSynchronousInvocation]) -> bool {
        allowed.iter().any(|entry| match entry {
            ServiceSynchronousInvocation::Service(name) => {
                name.as_ref() == self.application.as_ref()
                    || self
                        .declaration
                        .as_deref()
                        .is_some_and(|declaration| declaration == name.as_ref())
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
                declaration: std::sync::Arc::clone(declaration),
                package,
                application: Some(std::sync::Arc::clone(&self.application)),
            },
            (None, package) => SynchronousBoundaryTarget::Application {
                declaration: std::sync::Arc::clone(&self.application),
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
        declaration: std::sync::Arc<str>,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        application: Option<std::sync::Arc<str>>,
    },
    Selected {
        plan: build_providers::plans::ProviderPlanDigest,
        requirement: Option<std::sync::Arc<str>>,
        label: std::sync::Arc<str>,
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
                            schema.identity_text(receiver.application) == application.as_ref()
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
                                && schema.identity_text(receiver.trait_name) == declaration.as_ref()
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
                    schema.identity_text(name) == declaration.as_ref()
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
            target.identities.text(row.requirement_identity) == requirement.as_ref()
                || target.identities.text(row.declared_requirement_identity) == requirement.as_ref()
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
    plan_index: usize,       // Index into `selected` plans.
    requirement: &'plan str, // Canonical requirement identity for diagnostics.
    allowed_entries: &'plan [ServiceSynchronousInvocation], // Published `invokes` ceiling for this method.
    direct_entries: Vec<SynchronousEntryIdentity>, // Synchronous entries reached directly by this row.
    edges: Vec<(usize, Option<usize>)>, // `(target_plan_index, optional_specific_row)` calls.
}

struct PlanApplicationIndex<'plan> {
    by_receiver_app: Vec<(&'plan str, usize)>, // Sorted unique `(receiver_application, plan_index)`.
    by_unparam_trait: Vec<(&'plan str, usize)>, // Sorted unique unparameterized `(trait_name, plan_index)`.
    by_any_trait: Vec<(&'plan str, usize)>, // Sorted unique `(trait_name, plan_index)` across root and receivers.
}

impl<'plan> PlanApplicationIndex<'plan> {
    fn build(selected: &[&'plan ProviderPlan]) -> Self {
        let mut by_receiver_app = Vec::new();
        let mut by_unparam_trait = Vec::new();
        let mut by_any_trait = Vec::new();
        for (plan_index, &plan) in selected.iter().enumerate() {
            let schema = &plan.schema;
            by_any_trait.push((
                schema.identity_text(schema.declaration.trait_name),
                plan_index,
            ));
            for receiver in &schema.declaration.receiver_applications {
                by_receiver_app.push((schema.identity_text(receiver.application), plan_index));
                let trait_text = schema.identity_text(receiver.trait_name);
                by_any_trait.push((trait_text, plan_index));
                if receiver.argument_identities.is_empty()
                    && receiver.lifetime_argument_identities.is_empty()
                {
                    by_unparam_trait.push((trait_text, plan_index));
                }
            }
        }
        if by_receiver_app.len() > 1 && !by_receiver_app.is_sorted() {
            by_receiver_app.sort_unstable();
        }
        by_receiver_app.dedup();
        if by_unparam_trait.len() > 1 && !by_unparam_trait.is_sorted() {
            by_unparam_trait.sort_unstable();
        }
        by_unparam_trait.dedup();
        if by_any_trait.len() > 1 && !by_any_trait.is_sorted() {
            by_any_trait.sort_unstable();
        }
        by_any_trait.dedup();
        Self {
            by_receiver_app,
            by_unparam_trait,
            by_any_trait,
        }
    }

    fn collect_candidates(&self, invoked: &SynchronousBoundaryTarget, scratch: &mut Vec<usize>) {
        scratch.clear();
        let push_range = |table: &[(&str, usize)], key: &str, out: &mut Vec<usize>| {
            let start = table.partition_point(|&(text, _)| text < key);
            for &(_, entry_index) in table[start..].iter().take_while(|&&(text, _)| text == key) {
                out.push(entry_index);
            }
        };
        match invoked {
            SynchronousBoundaryTarget::Selected { .. } => {}
            SynchronousBoundaryTarget::Application {
                declaration,
                application: Some(application),
                ..
            } => {
                push_range(&self.by_receiver_app, application, scratch);
                push_range(&self.by_unparam_trait, declaration, scratch);
                if scratch.len() > 1 {
                    if !scratch.is_sorted() {
                        scratch.sort_unstable();
                    }
                    scratch.dedup();
                }
            }
            SynchronousBoundaryTarget::Application {
                declaration,
                application: None,
                ..
            } => {
                push_range(&self.by_any_trait, declaration, scratch);
            }
        }
    }

    fn match_plans<'a>(
        &self,
        selected: &[&'a ProviderPlan],
        invoked: &SynchronousBoundaryTarget,
        scratch: &mut Vec<usize>,
    ) -> (Option<(usize, &'a ProviderPlan)>, usize) {
        self.collect_candidates(invoked, scratch);
        let mut first_match: Option<(usize, &'a ProviderPlan)> = None;
        let mut match_count = 0usize;
        for &index in scratch.iter() {
            let target = selected[index];
            if invoked.matches_application(target) {
                if first_match.is_none() {
                    first_match = Some((index, target));
                }
                match_count += 1;
            }
        }
        (first_match, match_count)
    }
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
    let mut plans_by_application: Option<PlanApplicationIndex<'plan>> = None;
    let mut app_candidate_scratch: Vec<usize> = Vec::new();
    let mut plan_edge_offsets = Vec::with_capacity(selected.len() + 1);
    let mut plan_edge_targets: Vec<usize> = Vec::new();
    // Deduplicate outgoing plan edges with a single `u64` bitmask for <= 64 plans,
    // switching to a generation-stamped array above 64 to avoid per-plan allocations.
    let mut plan_edge_seen_gen: Vec<u32> = if selected.len() > 64 {
        vec![0u32; selected.len()]
    } else {
        Vec::new()
    };
    let mut plan_edge_gen = 0u32;
    plan_edge_offsets.push(0);
    let mut plan_row_offsets = Vec::with_capacity(selected.len() + 1);
    let mut flat_rows: Vec<RowComposition<'plan>> = Vec::new();
    plan_row_offsets.push(0);
    let mut diagnostics = Vec::new();
    for (source_index, source) in selected.iter().enumerate() {
        let mut plan_edge_mask = 0u64;
        if selected.len() > 64 {
            plan_edge_gen = plan_edge_gen.wrapping_add(1);
            if plan_edge_gen == 0 {
                plan_edge_seen_gen.fill(0);
                plan_edge_gen = 1;
            }
        }
        let invalid_applications = if source.rows.len() <= 1 {
            source
                .rows
                .first()
                .is_some_and(|row| source.identities.text(row.requirement_identity).is_empty())
        } else if source
            .rows
            .windows(2)
            .all(|pair| pair[0].requirement_identity < pair[1].requirement_identity)
        {
            source
                .rows
                .iter()
                .any(|row| source.identities.text(row.requirement_identity).is_empty())
        } else if source.rows.len() <= 16 {
            source.rows.iter().enumerate().any(|(row_index, row)| {
                source.identities.text(row.requirement_identity).is_empty()
                    || source.rows[..row_index]
                        .iter()
                        .any(|prev| prev.requirement_identity == row.requirement_identity)
            })
        } else {
            let mut applications = source
                .rows
                .iter()
                .map(|row| row.requirement_identity)
                .collect::<Vec<_>>();
            if !applications.is_sorted() {
                applications.sort_unstable();
            }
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
            plan_edge_offsets.push(plan_edge_targets.len());
            plan_row_offsets.push(flat_rows.len());
            continue;
        }
        let methods_by_key = (source.rows.len() > 4 && source.schema.declaration.methods.len() > 4)
            .then(|| {
                let mut rows: Vec<_> = source
                    .schema
                    .declaration
                    .methods
                    .iter()
                    .enumerate()
                    .map(|(method_index, method)| {
                        (&*method.name, method.requirement_identity, method_index)
                    })
                    .collect();
                if rows.len() > 1
                    && !rows
                        .is_sorted_by_key(|&(name, req, method_index)| (name, req, method_index))
                {
                    rows.sort_unstable_by_key(|&(name, req, method_index)| {
                        (name, req, method_index)
                    });
                }
                rows
            });
        for binding in &source.rows {
            let mut first_method = None;
            let mut method_count = 0usize;
            if let Some(ref method_index) = methods_by_key {
                if binding.declared_requirement_identity.is_valid()
                    && let Some(req_id) = source.schema.declaration.identities.id_at(
                        source
                            .identities
                            .text(binding.declared_requirement_identity),
                    )
                {
                    let key = (binding.method.as_ref(), req_id);
                    let start = method_index.partition_point(|&(name, req, _)| (name, req) < key);
                    for &(_, _, method_pos) in method_index[start..]
                        .iter()
                        .take_while(|&&(name, req, _)| (name, req) == key)
                    {
                        if first_method.is_none() {
                            first_method = Some(&source.schema.declaration.methods[method_pos]);
                        }
                        method_count += 1;
                    }
                }
            } else {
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
                ProviderBinding::FunctionField { .. }
                | ProviderBinding::Import { .. }
                | ProviderBinding::Syscall { .. }
                | ProviderBinding::CompilerIntrinsic { .. } => {
                    exact_authored_invocations(source, method).map(|entries| {
                        let entries: Vec<std::sync::Arc<str>> =
                            entries.into_iter().map(Into::into).collect();
                        let targets = entries
                            .iter()
                            .map(|declaration| SynchronousBoundaryTarget::Application {
                                declaration: std::sync::Arc::clone(declaration),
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
                    })
                }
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
                                    .map(|(entry_index, digest)| (digest, entry_index))
                                    .collect::<Vec<_>>(),
                                _ => selected
                                    .iter()
                                    .enumerate()
                                    .map(|(entry_index, target)| {
                                        (target.identity_digest(), entry_index)
                                    })
                                    .collect::<Vec<_>>(),
                            };
                            if entries.len() > 1
                                && !entries.is_sorted_by_key(|(digest, _)| *digest.as_bytes())
                            {
                                entries.sort_unstable_by_key(|(digest, _)| *digest.as_bytes());
                            }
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
                        if selected.len() > 4 {
                            let app_index = plans_by_application
                                .get_or_insert_with(|| PlanApplicationIndex::build(&selected));
                            let (matched, count) = app_index.match_plans(
                                &selected,
                                &invoked,
                                &mut app_candidate_scratch,
                            );
                            first_match = matched;
                            match_count = count;
                        } else {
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
                }
                match (match_count, first_match) {
                    (0, _) => {}
                    (1, Some((target_index, target_plan))) => {
                        let newly_added = if selected.len() <= 64 {
                            let bit = 1u64 << target_index;
                            if (plan_edge_mask & bit) == 0 {
                                plan_edge_mask |= bit;
                                true
                            } else {
                                false
                            }
                        } else if plan_edge_seen_gen[target_index] != plan_edge_gen {
                            plan_edge_seen_gen[target_index] = plan_edge_gen;
                            true
                        } else {
                            false
                        };
                        if newly_added {
                            plan_edge_targets.push(target_index);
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
            flat_rows.push(RowComposition {
                plan_index: source_index,
                requirement: source.schema.identity_text(method.requirement_identity),
                allowed_entries: &method.synchronous_invocations,
                direct_entries: facts.direct_entries,
                edges: row_edges,
            });
        }
        plan_edge_offsets.push(plan_edge_targets.len());
        plan_row_offsets.push(flat_rows.len());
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
            && let Some(cycle) = synchronous_cycle_from(
                start,
                &plan_edge_offsets,
                &plan_edge_targets,
                &mut color,
                &mut path,
            )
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
    let mut visited_gen = vec![0u32; flat_rows.len()];
    let mut current_gen = 0u32;
    let mut stack = Vec::new();
    let mut uncovered: Vec<&SynchronousEntryIdentity> = Vec::new();
    for (flat_index, row) in flat_rows.iter().enumerate() {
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
                if !uncovered.is_sorted() {
                    uncovered.sort_unstable();
                }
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
            &flat_rows,
            &plan_row_offsets,
            &mut visited_gen,
            current_gen,
            &mut stack,
            flat_index,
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
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok(())
}

fn collect_uncovered_reachable_entries<'a>(
    flat_rows: &'a [RowComposition<'_>],
    plan_row_offsets: &[usize],
    visited_gen: &mut [u32],
    current_gen: u32,
    stack: &mut Vec<usize>,
    start_flat_index: usize,
    allowed_entries: &[ServiceSynchronousInvocation],
    uncovered: &mut Vec<&'a SynchronousEntryIdentity>,
) {
    uncovered.clear();
    stack.clear();
    stack.push(start_flat_index);
    while let Some(flat_index) = stack.pop() {
        let Some(row) = flat_rows.get(flat_index) else {
            continue;
        };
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
            if target_plan + 1 >= plan_row_offsets.len() {
                continue;
            }
            let target_start = plan_row_offsets[target_plan];
            let target_end = plan_row_offsets[target_plan + 1];
            match target_row {
                Some(row_index) => {
                    let target_flat = target_start + row_index;
                    if target_flat < target_end {
                        stack.push(target_flat);
                    }
                }
                None => {
                    for target_flat in target_start..target_end {
                        stack.push(target_flat);
                    }
                }
            }
        }
    }
    if uncovered.len() > 1 {
        if !uncovered.is_sorted() {
            uncovered.sort_unstable();
        }
        uncovered.dedup();
    }
}

fn exact_selected_synchronous_plans<'plan>(
    selected_plans: impl IntoIterator<Item = &'plan ProviderPlan>,
) -> Result<Vec<&'plan ProviderPlan>, Vec<diagnostics::Diagnostic>> {
    let input: Vec<&'plan ProviderPlan> = selected_plans.into_iter().collect();
    let mut selected: Vec<&'plan ProviderPlan> = Vec::with_capacity(input.len());
    let mut diagnostics = Vec::new();
    let duplicate_plan = if input.len() > 16 {
        let mut by_ptr: Vec<(usize, usize)> = input
            .iter()
            .enumerate()
            .filter(|(_, plan)| !plan.name.is_empty())
            .map(|(index, plan)| ((*plan as *const ProviderPlan) as usize, index))
            .collect();
        if by_ptr.len() > 1 && !by_ptr.is_sorted() {
            by_ptr.sort_unstable();
        }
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
            selected
                .iter()
                .any(|&existing| std::ptr::eq(existing, plan))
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

    let mut seen_schemas = SeenSchemaSlots::with_capacity(selected.len());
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
        if !seen_schemas.insert(schema_identity) {
            diagnostics.push(diagnostics::Diagnostic::error(format!(
                "selected synchronous-invocation schema `{}` is realized by more than one selected ProviderPlan",
                plan.schema.identity_text(plan.schema.declaration.trait_name),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::TargetProviderInvalid));
        }
    }

    if diagnostics.is_empty() {
        Ok(selected)
    } else {
        Err(diagnostics)
    }
}

type SchemaSlotKey<'a> = (
    Option<semantic_vocabulary::PackageKeyIdentity>,
    &'a str,
    Option<&'a str>,
);

struct SchemaSlotHasher(u64);

impl std::hash::Hasher for SchemaSlotHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

fn hash_schema_slot(key: &SchemaSlotKey<'_>) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    let mut hasher = SchemaSlotHasher(0xcbf2_9ce4_8422_2325);
    key.hash(&mut hasher);
    hasher.finish()
}

const SCHEMA_SLOT_EMPTY: u32 = u32::MAX;

/// Inline-first open-addressed set detecting duplicate selected schema slots.
struct SeenSchemaSlots<'a> {
    entries: Vec<(u64, SchemaSlotKey<'a>)>, // `(fnv1a_hash, key)` pairs; scanned linearly until > `INLINE_LIMIT`.
    slots: Option<std::sync::Arc<[u32]>>, // Power-of-two open-addressed index table promoted past 16 entries; `u32::MAX` = empty.
}

impl<'a> SeenSchemaSlots<'a> {
    const INLINE_LIMIT: usize = 16;

    fn with_capacity(expected: usize) -> Self {
        Self {
            entries: Vec::with_capacity(expected),
            slots: None,
        }
    }

    fn insert(&mut self, key: SchemaSlotKey<'a>) -> bool {
        let hash = hash_schema_slot(&key);
        if self.slots.is_none() {
            if self
                .entries
                .iter()
                .any(|(entry_hash, existing)| *entry_hash == hash && *existing == key)
            {
                return false;
            }
            self.entries.push((hash, key));
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots((Self::INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        // Keep load factor <= 0.7 using integer arithmetic (`* 10 > * 7`) to avoid floating-point math.
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = self
            .slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("unique promoted slots");
        let mask = slots.len() - 1;
        let mut slot_position = (hash as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == SCHEMA_SLOT_EMPTY {
                let entry_index = self.entries.len();
                let compact_index =
                    u32::try_from(entry_index).expect("schema slot count fits in u32");
                debug_assert_ne!(compact_index, SCHEMA_SLOT_EMPTY);
                self.entries.push((hash, key));
                slots[slot_position] = compact_index;
                return true;
            }
            let (entry_hash, existing) = &self.entries[slot_value as usize];
            if *entry_hash == hash && *existing == key {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![SCHEMA_SLOT_EMPTY; capacity];
        let mask = capacity - 1;
        for (entry_index, &(entry_hash, _)) in self.entries.iter().enumerate() {
            let compact_index = u32::try_from(entry_index).expect("schema slot count fits in u32");
            debug_assert_ne!(compact_index, SCHEMA_SLOT_EMPTY);
            let mut slot_position = (entry_hash as usize) & mask;
            while slots[slot_position] != SCHEMA_SLOT_EMPTY {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = compact_index;
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

// Three-color DFS (`0` = unvisited, `1` = active on current path, `2` = finished);
// returns the exact cycle slice starting at the first repeated node.
fn synchronous_cycle_from(
    node: usize,
    edge_offsets: &[usize],
    edge_targets: &[usize],
    color: &mut [u8],
    path: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    color[node] = 1;
    path.push(node);
    for &target in &edge_targets[edge_offsets[node]..edge_offsets[node + 1]] {
        if color[target] == 0 {
            if let Some(cycle) =
                synchronous_cycle_from(target, edge_offsets, edge_targets, color, path)
            {
                return Some(cycle);
            }
        } else if color[target] == 1 {
            let start = path.iter().position(|&member| member == target)?;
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
            ServiceSynchronousInvocation::Service(name) => Ok(name.to_string()),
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

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::{
        ProviderIdentityTable, ServiceReceiverApplication, ServiceSchema, ServiceSurface,
    };
    use semantic_vocabulary::PackageKeyIdentity;

    fn plan_with_receivers(
        name: &str,
        root_trait: &str,
        root_pkg: Option<PackageKeyIdentity>,
        receivers: &[(&str, &str, Option<PackageKeyIdentity>, bool)],
    ) -> ProviderPlan {
        let mut ids = ProviderIdentityTable::default();
        let trait_name = ids.intern(root_trait);
        let argument = ids.intern("u64");
        let receiver_applications = receivers
            .iter()
            .map(|&(app, tr, pkg, has_arg)| ServiceReceiverApplication {
                application: ids.intern(app),
                trait_name: ids.intern(tr),
                trait_package_identity: pkg,
                argument_identities: if has_arg { vec![argument] } else { vec![] },
                lifetime_argument_identities: vec![],
                requirement_identities: vec![],
            })
            .collect();
        ProviderPlan {
            name: Box::from(name),
            schema: ServiceSchema::from_declaration(std::sync::Arc::new(ServiceSurface {
                trait_name,
                trait_package_identity: root_pkg,
                receiver_applications,
                identities: ids,
                ..ServiceSurface::default()
            })),
            ..ProviderPlan::default()
        }
    }

    #[test]
    fn plan_application_index_matches_linear_scan_across_all_query_shapes() {
        let pkg_a = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();
        let p0 = plan_with_receivers(
            "p0",
            "Alpha",
            Some(pkg_a),
            &[("Alpha", "Alpha", Some(pkg_a), false)],
        );
        let p1 = plan_with_receivers(
            "p1",
            "Beta",
            Some(pkg_a),
            &[
                ("Beta", "Beta", Some(pkg_a), false),
                ("Shared<u64>", "Shared", Some(pkg_a), true),
            ],
        );
        let p2 = plan_with_receivers(
            "p2",
            "Gamma",
            Some(pkg_b),
            &[("Alpha", "Alpha", Some(pkg_b), false)],
        );
        let p3 = plan_with_receivers(
            "p3",
            "Delta",
            None,
            &[("Unparam", "Shared", Some(pkg_b), false)],
        );
        let p4 = plan_with_receivers("p4", "BareOnly", Some(pkg_a), &[]);
        let selected: Vec<&ProviderPlan> = vec![&p0, &p1, &p2, &p3, &p4];
        let index = PlanApplicationIndex::build(&selected);
        let mut scratch = Vec::new();

        let queries = [
            SynchronousBoundaryTarget::Application {
                declaration: "Alpha".into(),
                package: None,
                application: Some("Alpha".into()),
            },
            SynchronousBoundaryTarget::Application {
                declaration: "Alpha".into(),
                package: Some(pkg_b),
                application: Some("Alpha".into()),
            },
            SynchronousBoundaryTarget::Application {
                declaration: "Shared".into(),
                package: None,
                application: Some("Shared<u64>".into()),
            },
            SynchronousBoundaryTarget::Application {
                declaration: "Shared".into(),
                package: Some(pkg_a),
                application: None,
            },
            SynchronousBoundaryTarget::Application {
                declaration: "BareOnly".into(),
                package: Some(pkg_a),
                application: None,
            },
            SynchronousBoundaryTarget::Application {
                declaration: "Missing".into(),
                package: None,
                application: Some("Missing".into()),
            },
        ];

        for query in &queries {
            let (indexed_first, indexed_count) = index.match_plans(&selected, query, &mut scratch);
            let mut linear_first = None;
            let mut linear_count = 0usize;
            for (i, &target) in selected.iter().enumerate() {
                if query.matches_application(target) {
                    if linear_first.is_none() {
                        linear_first = Some((i, target));
                    }
                    linear_count += 1;
                }
            }
            assert_eq!(indexed_count, linear_count);
            assert_eq!(
                indexed_first.map(|(i, p)| (i, p.name.as_ref())),
                linear_first.map(|(i, p)| (i, p.name.as_ref()))
            );
        }
    }

    #[test]
    fn seen_schema_slots_promotes_past_inline_limit_and_detects_duplicates() {
        let names: Vec<String> = (0..24).map(|step| format!("Schema_{step:02}")).collect();
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x33; 32]).unwrap();
        let mut seen = SeenSchemaSlots::with_capacity(names.len());
        for (step, name) in names.iter().enumerate().rev() {
            let key = (
                Some(package),
                name.as_str(),
                (step % 2 == 0).then_some("App"),
            );
            assert!(seen.insert(key));
            assert!(!seen.insert(key));
        }
        assert!(seen.slots.is_some());
        assert_eq!(seen.entries.len(), 24);
        assert!(!seen.insert((Some(package), names[0].as_str(), Some("App"))));
        assert!(seen.insert((Some(package), names[0].as_str(), None)));
    }
}
