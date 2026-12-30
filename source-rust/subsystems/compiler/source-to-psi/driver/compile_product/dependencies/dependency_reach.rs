use super::super::{
    Arc, Diagnostic, DriverRefusalKind, LoweredExport, LoweredRequirement,
    SideTableProviderSelection,
};

// Published service parents already contain the transitive closure. Require
// an unambiguous application for every member of the deferred ceiling.
pub(in super::super) fn ceiling_applications(
    module: &terminal_psi::TerminalModule,
    declaration: &terminal_psi::ServiceDeclaration,
) -> Result<Vec<String>, Vec<Diagnostic>> {
    std::iter::once(declaration.id)
        .chain(declaration.parents.iter().copied())
        .map(|id| {
            let row = module
                .service(id)
                .ok_or_else(|| vec![Diagnostic::error("missing boundary service")])?;
            let name = module.identities.text(row.identity).ok_or_else(|| {
                vec![Diagnostic::error(
                    "service declaration lost its application",
                )]
            })?;
            if module
                .interfaces
                .services
                .iter()
                .any(|other| other.id != id && other.identity == row.identity)
            {
                return Err(vec![Diagnostic::error(
                    "ambiguous dependency service application",
                )]);
            }
            Ok(name.to_owned())
        })
        .collect()
}

pub(in super::super) struct TargetDependencyReachOutcome {
    pub closed: psi_provider_selections::logical_reach::ClosedLogicalProviderReach,
    pub admitted_paths: Arc<[psi_provider_selections::dependency_reach::AdmittedUnsafeCall]>,
    pub demand_roots: Arc<[semantic_vocabulary::MachineId]>,
    pub selected_requirements: Arc<[semantic_vocabulary::BoundaryMachineId]>,
    pub selected_covered_by_entries: bool,
    pub numeric_support: Option<language_core::float_operations::NumericTargetCapabilities>,
    pub analyses: Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
}

pub(in super::super) struct TargetDependencyReachInputs<'a> {
    pub exports: &'a [LoweredExport],
    pub side_table_explicit_providers: &'a [SideTableProviderSelection],
    pub lowered_requirements: &'a [LoweredRequirement],
    pub numeric_support: Option<&'a language_core::float_operations::NumericTargetCapabilities>,
    pub reach_policy: &'a semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
    pub unsafe_services: &'a semantic_vocabulary::dependency_reach::UnsafeServices,
    pub summary: &'a checked_program_to_psi::AcceptedTerminalSummary,
    pub audit: bool,
    pub reusable_analyses:
        &'a mut Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
}

pub(in super::super) struct SharedTargetDependencyReachInputs<'a> {
    pub exports: &'a [LoweredExport],
    pub side_table_explicit_providers: &'a [SideTableProviderSelection],
    pub req_by_owner: &'a [(
        symbol_resolved_trees::side_table::SymbolId,
        semantic_vocabulary::BoundaryMachineId,
    )],
    pub numeric_support: Option<&'a language_core::float_operations::NumericTargetCapabilities>,
    pub reach_policy: &'a semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
    pub unsafe_services: &'a semantic_vocabulary::dependency_reach::UnsafeServices,
    pub imported_calls: &'a semantic_vocabulary::dependency_reach::DependencyCallOrigins,
    pub shared_analyses: Option<&'a terminal_semantics::module_analyses::ModuleAnalyses<'a>>,
    pub shared_direct_cache: Option<&'a psi_provider_selections::SharedDirectModuleCache<'a>>,
    pub audit: bool,
}

pub(in super::super) fn close_and_check_target_dependency_reach_shared<'a>(
    module: &'a terminal_psi::TerminalModule,
    identity: terminal_psi::TerminalPsiIdentity,
    target: &str,
    inputs: SharedTargetDependencyReachInputs<'a>,
) -> Result<TargetDependencyReachOutcome, Vec<Diagnostic>> {
    let provider_reach = psi_provider_selections::logical_reach::ProviderReach::with_shared(
        module,
        identity,
        inputs.shared_analyses,
        inputs.shared_direct_cache,
    );
    run_target_dependency_reach_with_provider(
        module,
        &provider_reach,
        target,
        inputs.exports,
        inputs.side_table_explicit_providers,
        inputs.req_by_owner,
        inputs.numeric_support,
        inputs.reach_policy,
        inputs.unsafe_services,
        inputs.imported_calls,
        inputs.audit,
    )
}

pub(in super::super) fn close_and_check_target_dependency_reach(
    module: &terminal_psi::TerminalModule,
    identity: terminal_psi::TerminalPsiIdentity,
    target: &str,
    inputs: TargetDependencyReachInputs<'_>,
) -> Result<TargetDependencyReachOutcome, Vec<Diagnostic>> {
    let TargetDependencyReachInputs {
        exports,
        side_table_explicit_providers,
        lowered_requirements,
        numeric_support,
        reach_policy,
        unsafe_services,
        summary,
        audit,
        reusable_analyses,
    } = inputs;
    let provider_reach =
        psi_provider_selections::logical_reach::ProviderReach::with_identity_and_analyses(
            module,
            identity,
            reusable_analyses.take(),
        );
    let mut req_by_owner: Vec<_> = lowered_requirements
        .iter()
        .map(|row| (row.requirement.owner, row.boundary))
        .collect();
    req_by_owner.sort_unstable_by_key(|&(owner, _)| owner);
    let imported_calls = if reach_policy.edges.is_empty() {
        Default::default()
    } else {
        summary.dependency_calls()
    };
    let outcome = run_target_dependency_reach_with_provider(
        module,
        &provider_reach,
        target,
        exports,
        side_table_explicit_providers,
        &req_by_owner,
        numeric_support,
        reach_policy,
        unsafe_services,
        &imported_calls,
        audit,
    );
    let recovered_analyses = provider_reach.into_reusable_analyses();
    match outcome {
        Ok(mut outcome) => {
            outcome.analyses = recovered_analyses;
            Ok(outcome)
        }
        Err(diagnostics) => {
            *reusable_analyses = recovered_analyses;
            Err(diagnostics)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_target_dependency_reach_with_provider(
    module: &terminal_psi::TerminalModule,
    provider_reach: &psi_provider_selections::logical_reach::ProviderReach<'_>,
    target: &str,
    exports: &[LoweredExport],
    side_table_explicit_providers: &[SideTableProviderSelection],
    req_by_owner: &[(
        symbol_resolved_trees::side_table::SymbolId,
        semantic_vocabulary::BoundaryMachineId,
    )],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    reach_policy: &semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
    unsafe_services: &semantic_vocabulary::dependency_reach::UnsafeServices,
    imported_calls: &semantic_vocabulary::dependency_reach::DependencyCallOrigins,
    audit: bool,
) -> Result<TargetDependencyReachOutcome, Vec<Diagnostic>> {
    let entry = if !module.interfaces.program_entry_contracts.is_empty() {
        let contract = module.program_entry_contract(target).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::PublicationRefusalKind::MissingTargetEntry),
            ]
        })?;
        module.machine(contract.entry).ok_or_else(|| {
            vec![
                Diagnostic::error("selected target entry has no exact executable machine")
                    .with_refusal_kind(diagnostics::PublicationRefusalKind::MissingTargetEntry),
            ]
        })?;
        Some(contract.entry)
    } else if !exports.is_empty() {
        // A declaration product has no program entry. Its incidental first
        // machine may even be exported only on a different target.
        None
    } else {
        match module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => Some(machine),
            Some(terminal_psi::TargetMachineCallable::Boundary(_)) | None => None,
        }
    };
    let mut demand_roots: Vec<semantic_vocabulary::MachineId> = entry.into_iter().collect();
    for export in exports {
        if export.target.canonical_name() == target && !demand_roots.contains(&export.machine) {
            demand_roots.push(export.machine);
        }
    }
    let mut selected: Vec<semantic_vocabulary::BoundaryMachineId> = Vec::new();
    let has_applied_selection = side_table_explicit_providers.iter().any(|choice| {
        choice.subject.application.is_some()
            && choice
                .target
                .is_none_or(|choice_target| choice_target.canonical_name() == target)
    });
    let matching_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = if has_applied_selection
    {
        let mut target_applications: Vec<_> = module
            .interfaces
            .provider_selections
            .iter()
            .filter(|choice| choice.target.as_ref() == target)
            .map(|choice| choice.schema_application)
            .collect();
        target_applications.sort_unstable();
        target_applications.dedup();
        let mut boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| {
                target_applications
                    .binary_search(&candidate.receiving_application)
                    .is_ok()
                    || target_applications
                        .binary_search(&candidate.declaration_application)
                        .is_ok()
            })
            .map(|candidate| candidate.boundary)
            .collect();
        boundaries.sort_unstable();
        boundaries.dedup();
        boundaries
    } else {
        Vec::new()
    };
    for selection in side_table_explicit_providers.iter().filter(|choice| {
        choice
            .target
            .is_none_or(|choice_target| choice_target.canonical_name() == target)
    }) {
        let is_applied = selection.subject.application.is_some();
        let owner = selection.subject.symbol;
        let start = req_by_owner.partition_point(|&(candidate, _)| candidate < owner);
        for &(candidate, boundary) in &req_by_owner[start..] {
            if candidate != owner {
                break;
            }
            if !is_applied || matching_boundaries.binary_search(&boundary).is_ok() {
                selected.push(boundary);
            }
        }
    }
    selected.sort_unstable();
    selected.dedup();

    let mut normalized_demand_roots = demand_roots.clone();
    if normalized_demand_roots.len() > 1 {
        if !normalized_demand_roots.is_sorted() {
            normalized_demand_roots.sort_unstable();
        }
        normalized_demand_roots.dedup();
    }
    let mut overlay = None;
    let psi_provider_selections::logical_reach::ProviderClosureOutcome {
        closed,
        selected_covered_by_entries,
    } = provider_reach.close_with_overlay(
        psi_provider_selections::logical_reach::ProviderClosureRequest {
            target,
            entry_roots: &demand_roots,
            selected_requirements: &selected,
            numeric_support,
            analyses: None,
        },
        &mut overlay,
    )?;
    let mut roots = demand_roots;
    if !selected.is_empty() {
        roots.extend(
            closed
                .bindings()
                .iter()
                .filter(|row| selected.binary_search(&row.boundary).is_ok())
                .map(|row| row.machine),
        );
    }
    if roots.len() > 1 {
        if !roots.is_sorted() {
            roots.sort_unstable();
        }
        roots.dedup();
    }
    let source_reach = psi_provider_selections::dependency_reach::SourceReach {
        policy: reach_policy,
        unsafe_services,
        imported_calls,
    };
    let entry_callables: Vec<semantic_vocabulary::TargetMachineCallable> = roots
        .into_iter()
        .map(semantic_vocabulary::TargetMachineCallable::Machine)
        .collect();
    let admitted_paths =
        psi_provider_selections::dependency_reach::check_provider_reach_with_overlay(
            overlay,
            provider_reach,
            &entry_callables,
            closed.bindings(),
            Some(target),
            source_reach,
            if audit {
                psi_provider_selections::dependency_reach::Findings::PackageAudit
            } else {
                psi_provider_selections::dependency_reach::Findings::Admission
            },
        )?;
    Ok(TargetDependencyReachOutcome {
        closed,
        admitted_paths: Arc::from(admitted_paths),
        demand_roots: Arc::from(normalized_demand_roots),
        selected_requirements: Arc::from(selected),
        selected_covered_by_entries,
        numeric_support: numeric_support.cloned(),
        analyses: None,
    })
}

/// Resolve each ceiling against the declarations made by that edge's requester.
pub(in super::super) fn resolve_deferred_services(
    mut policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    resolved: &[(String, Vec<String>)],
    applications: &[([u8; 32], Vec<String>)],
) -> Result<Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>, Vec<Diagnostic>> {
    let Some(first_edge) = policy
        .edges
        .iter()
        .position(|edge| edge.max_reach.deferred_service_paths().next().is_some())
    else {
        return Ok(policy);
    };

    // Keep an owned policy in its original allocation and leave a shared
    // policy untouched when no edge needs a replacement.
    let root = policy.root;
    let policy_data = Arc::make_mut(&mut policy);
    for edge in &mut policy_data.edges[first_edge..] {
        if edge.max_reach.deferred_service_paths().next().is_none() {
            continue;
        }
        let unresolved = |path: &str| {
            format!(
                "dependency `{}` ceiling names Build service `{path}`, which the Product did not resolve",
                edge.alias
            )
        };
        edge.max_reach = edge
            .max_reach
            .resolve_deferred(|path| {
                if edge.requester == root {
                    return resolved
                        .iter()
                        .find(|(authored, _)| authored == path)
                        .map(|(_, identities)| identities.clone())
                        .ok_or_else(|| unresolved(path));
                }
                let mut selections = policy_data.service_descriptions.iter().filter(|entry| {
                    Some(entry.requester) == edge.requester && entry.path.as_ref() == path
                });
                let selected = selections.next().ok_or_else(|| unresolved(path))?;
                if selections.any(|other| other.declaration != selected.declaration) {
                    return Err(unresolved(path));
                }
                // A retained boundary can be unused. Only emitted applications
                // of that exact declaration contribute authority in this Product.
                Ok(applications
                    .iter()
                    .filter(|(declaration, _)| declaration == &selected.declaration)
                    .flat_map(|(_, identities)| identities.iter().cloned())
                    .collect())
            })
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
                ]
            })?;
    }
    Ok(policy)
}
