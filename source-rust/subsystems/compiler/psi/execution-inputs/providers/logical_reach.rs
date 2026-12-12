//! Follow the published program's calls, including scalar evaluation and chosen provider bodies.
use std::cell::OnceCell;

use diagnostics::Diagnostic;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_psi::TerminalModule;
use terminal_semantics::callable_values::{BoundCallableValues, CallableBoundaryImplementation};
use terminal_semantics::module_analyses::ModuleAnalyses;
use terminal_semantics::synchronous_calls::SynchronousCallGraph;

fn defect(detail: String) -> Diagnostic {
    Diagnostic::error(format!(
        "cannot determine executable boundary supply: {detail}"
    ))
    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)
}

pub fn boundary_call_reach(
    module: &TerminalModule,
    entry: MachineId,
    implementations: &[CallableBoundaryImplementation],
    target: Option<&str>,
) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
    let analyses = terminal_semantics::synchronous_calls::call_analyses(module).map_err(defect)?;
    BoundaryCallReach::new(&analyses, implementations).reach(entry, target)
}

/// Boundary reach under one set of selected provider bodies.
///
/// Provider closure asks about the entry and about each selected body under
/// the same bodies. Every question used to build its own call graph and its
/// own callable values for the whole module; this builds each once per set
/// and only when a question first needs it, so refusals keep their order.
pub struct BoundaryCallReach<'a, 'm> {
    analyses: &'a ModuleAnalyses<'m>,
    implementations: &'a [CallableBoundaryImplementation],
    graph: OnceCell<Result<SynchronousCallGraph<'a>, String>>,
    values: OnceCell<Result<BoundCallableValues<'a>, String>>,
}

impl<'a, 'm> BoundaryCallReach<'a, 'm> {
    pub fn new(
        analyses: &'a ModuleAnalyses<'m>,
        implementations: &'a [CallableBoundaryImplementation],
    ) -> Self {
        Self {
            analyses,
            implementations,
            graph: OnceCell::new(),
            values: OnceCell::new(),
        }
    }

    pub fn reach(
        &self,
        entry: MachineId,
        target: Option<&str>,
    ) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
        let module = self.analyses.module();
        let implementations = self.implementations;
        let graph = self
            .graph
            .get_or_init(|| {
                self.analyses.calls().with_boundary_calls(
                    implementations
                        .iter()
                        .map(|row| (row.boundary, row.machine)),
                )
            })
            .as_ref()
            .map_err(|error| defect(error.clone()))?;
        let scalar_roots = graph
            .scalar_evaluation_roots(&[entry], target)
            .map_err(defect)?;
        let mut roots = vec![entry];
        let mut boundaries = Vec::new();
        let implementations_sorted =
            implementations.len() > 16 && implementations.is_sorted_by_key(|row| row.boundary);
        for root in scalar_roots {
            match root {
                semantic_vocabulary::TargetMachineCallable::Machine(machine) => roots.push(machine),
                semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                    boundaries.push(boundary);
                    let matched = boundary
                        .get()
                        .checked_sub(1)
                        .and_then(|slot| usize::try_from(slot).ok())
                        .and_then(|slot| implementations.get(slot))
                        .filter(|row| row.boundary == boundary)
                        .or_else(|| {
                            if implementations_sorted {
                                implementations
                                    .binary_search_by_key(&boundary, |row| row.boundary)
                                    .ok()
                                    .map(|position| &implementations[position])
                            } else {
                                implementations.iter().find(|row| row.boundary == boundary)
                            }
                        });
                    if let Some(row) = matched {
                        roots.push(row.machine);
                    }
                }
            }
        }
        if roots.len() > 1 {
            if !roots.is_sorted() {
                roots.sort_unstable();
            }
            roots.dedup();
        }
        let values = self
            .values
            .get_or_init(|| self.analyses.bound_callable_values(implementations))
            .as_ref()
            .map_err(|error| defect(error.clone()))?;
        if roots.len() == 1 && boundaries.is_empty() {
            let mut reached = terminal_semantics::callable_values::boundary_call_reach_in(
                module, values, roots[0],
            )
            .map_err(defect)?;
            if reached.boundaries.len() > 1 {
                if !reached.boundaries.is_sorted() {
                    reached.boundaries.sort_unstable();
                }
                reached.boundaries.dedup();
            }
            if reached.reached_machines.len() > 1 {
                if !reached.reached_machines.is_sorted() {
                    reached.reached_machines.sort_unstable();
                }
                reached.reached_machines.dedup();
            }
            return Ok(reached);
        }
        let mut reached_machines = Vec::new();
        for root in roots {
            let reached =
                terminal_semantics::callable_values::boundary_call_reach_in(module, values, root)
                    .map_err(defect)?;
            boundaries.extend(reached.boundaries);
            reached_machines.extend(reached.reached_machines);
        }
        if boundaries.len() > 1 {
            if !boundaries.is_sorted() {
                boundaries.sort_unstable();
            }
            boundaries.dedup();
        }
        if reached_machines.len() > 1 {
            if !reached_machines.is_sorted() {
                reached_machines.sort_unstable();
            }
            reached_machines.dedup();
        }
        Ok(terminal_semantics::callable_values::ReachedBoundaryCalls {
            boundaries,
            reached_machines,
        })
    }
}

/// All actually reached boundaries and their chosen checked implementations.
/// Retained candidates remain available code; only invocations add demand.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedLogicalProviderReach {
    entry: Option<MachineId>,
    selected_requirements: Vec<BoundaryMachineId>,
    selection: terminal_semantics::logical_providers::ClosedLogicalProviders,
    bindings: Vec<CallableBoundaryImplementation>,
}

impl ClosedLogicalProviderReach {
    pub fn into_parts(
        self,
    ) -> (
        terminal_semantics::logical_providers::ClosedLogicalProviders,
        Vec<CallableBoundaryImplementation>,
    ) {
        (self.selection, self.bindings)
    }

    pub fn roots(&self) -> (Option<MachineId>, &[BoundaryMachineId]) {
        (self.entry, &self.selected_requirements)
    }

    pub fn requirements(&self) -> &[BoundaryMachineId] {
        self.selection.requirements()
    }
    pub fn selection(&self) -> &terminal_semantics::logical_providers::ClosedLogicalProviders {
        &self.selection
    }
    pub fn bindings(&self) -> &[CallableBoundaryImplementation] {
        &self.bindings
    }
}

/// A provider closure and the permission checks on its roots read the same
/// immutable module. Binding overlays remain specific to each selected set.
pub struct ProviderReach<'m> {
    module: &'m TerminalModule,
    identity: Option<terminal_psi::TerminalPsiIdentity>,
    analyses: OnceCell<Result<ModuleAnalyses<'m>, String>>,
}

impl<'m> ProviderReach<'m> {
    pub fn new(module: &'m TerminalModule) -> Self {
        Self {
            module,
            identity: None,
            analyses: OnceCell::new(),
        }
    }

    /// Reuse the sealed identity already computed for `module` (e.g. from a
    /// `ClosedTerminalModule` or `CanonicalTerminalArtifact`) so provider
    /// closure does not re-encode and re-hash the module.
    pub fn with_identity(
        module: &'m TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
    ) -> Self {
        Self {
            module,
            identity: Some(identity),
            analyses: OnceCell::new(),
        }
    }

    pub(crate) fn module(&self) -> &'m TerminalModule {
        self.module
    }

    pub(crate) fn analyses(&self) -> Result<&ModuleAnalyses<'m>, &String> {
        self.analyses
            .get_or_init(|| terminal_semantics::synchronous_calls::call_analyses(self.module))
            .as_ref()
    }
}

pub fn close_providers(
    module: &TerminalModule,
    target: &str,
    entry: Option<MachineId>,
    selected_requirements: &[BoundaryMachineId],
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    ProviderReach::new(module).close(target, entry, selected_requirements)
}

/// Close reached logical providers using an already-verified module identity
/// and shared [`ModuleAnalyses`], avoiding redundant module hashing and
/// whole-module callable-value projection.
pub fn close_providers_with_analyses(
    module: &TerminalModule,
    identity: terminal_psi::TerminalPsiIdentity,
    analyses: &ModuleAnalyses<'_>,
    target: &str,
    entry: Option<MachineId>,
    selected_requirements: &[BoundaryMachineId],
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    if !std::ptr::eq(analyses.module(), module) {
        return ProviderReach::with_identity(module, identity).close(
            target,
            entry,
            selected_requirements,
        );
    }
    let roots = entry.as_slice();
    close_roots_with_analyses(
        module,
        identity,
        Ok(analyses),
        target,
        roots,
        selected_requirements,
        None,
    )
}

pub fn close_providers_with_numeric_support(
    module: &TerminalModule,
    target: &str,
    entry: Option<MachineId>,
    selected_requirements: &[BoundaryMachineId],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    ProviderReach::new(module).close_with_numeric_support(
        target,
        entry,
        selected_requirements,
        numeric_support,
    )
}

impl ProviderReach<'_> {
    pub fn close(
        &self,
        target: &str,
        entry: Option<MachineId>,
        selected_requirements: &[BoundaryMachineId],
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        self.close_with_numeric_support(target, entry, selected_requirements, None)
    }

    pub fn close_with_numeric_support(
        &self,
        target: &str,
        entry: Option<MachineId>,
        selected_requirements: &[BoundaryMachineId],
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        self.close_roots_with_numeric_support(
            target,
            entry.as_slice(),
            selected_requirements,
            numeric_support,
        )
    }

    pub fn close_roots_with_numeric_support(
        &self,
        target: &str,
        entry_roots: &[MachineId],
        selected_requirements: &[BoundaryMachineId],
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        let module = self.module;
        let program = match self.identity {
            Some(identity) => identity,
            None => terminal_codec::terminal_psi_identity(module).map_err(|error| {
                vec![
                    Diagnostic::error(format!(
                        "provider closure lost its canonical identity: {error:?}"
                    ))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                ]
            })?,
        };
        // A module that repeats a machine is refused only when a question needs
        // the call graph, as before.
        close_roots_with_analyses(
            module,
            program,
            self.analyses(),
            target,
            entry_roots,
            selected_requirements,
            numeric_support,
        )
    }
}

fn close_roots_with_analyses(
    module: &TerminalModule,
    program: terminal_psi::TerminalPsiIdentity,
    analyses: Result<&ModuleAnalyses<'_>, &String>,
    target: &str,
    entry_roots: &[MachineId],
    selected_requirements: &[BoundaryMachineId],
    numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
    let mut bindings = Vec::new();
    let mut reached = Vec::new();
    let machine_id_bound = module
        .machines
        .iter()
        .map(|machine| machine.id.get() as usize)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1))
        .min(module.machines.len().saturating_mul(4).saturating_add(64));
    let mut invoked_dense = vec![false; machine_id_bound];
    let mut invoked_overflow = Vec::new();
    let is_invoked = |id: semantic_vocabulary::MachineId,
                      dense: &[bool],
                      overflow: &[semantic_vocabulary::MachineId]| {
        let raw = id.get() as usize;
        if raw < dense.len() {
            dense[raw]
        } else {
            overflow.binary_search(&id).is_ok()
        }
    };
    let mark_invoked = |ids: &[semantic_vocabulary::MachineId],
                        dense: &mut [bool],
                        overflow: &mut Vec<semantic_vocabulary::MachineId>| {
        for &id in ids {
            let raw = id.get() as usize;
            if raw < dense.len() {
                dense[raw] = true;
            } else if overflow.last().is_none_or(|&last| last < id) {
                overflow.push(id);
            } else if let Err(insert_index) = overflow.binary_search(&id) {
                overflow.insert(insert_index, id);
            }
        }
    };
    loop {
        let reach = analyses
            .map(|analyses| BoundaryCallReach::new(analyses, &bindings))
            .map_err(|error| vec![defect(error.clone())]);
        let reach_from = |entry| {
            reach
                .as_ref()
                .map_err(Clone::clone)?
                .reach(entry, Some(target))
                .map_err(|error| vec![error])
        };
        reached.clear();
        invoked_dense.fill(false);
        invoked_overflow.clear();
        for &root in entry_roots {
            if !is_invoked(root, &invoked_dense, &invoked_overflow) {
                let sub = reach_from(root)?;
                reached.extend(sub.boundaries);
                if !sub.reached_machines.is_empty() {
                    mark_invoked(
                        &sub.reached_machines,
                        &mut invoked_dense,
                        &mut invoked_overflow,
                    );
                }
            }
        }
        // Walk callback-free selected provider roots before those with
        // callable formals and accumulate reached machines, so a selected
        // provider called by another selected root (such as a physical
        // entry adapter calling a scoped callback helper) receives its
        // concrete caller actuals instead of being analyzed as an uncalled
        // root with unresolved callback arrivals.
        if !selected_requirements.is_empty() && !bindings.is_empty() {
            let mut selected_bindings: Vec<(bool, &CallableBoundaryImplementation)> = bindings
                .iter()
                .filter(|binding| {
                    binding
                        .boundary
                        .get()
                        .checked_sub(1)
                        .and_then(|slot| usize::try_from(slot).ok())
                        .is_some_and(|slot| {
                            selected_requirements.get(slot) == Some(&binding.boundary)
                        })
                        || selected_requirements
                            .binary_search(&binding.boundary)
                            .is_ok()
                })
                .map(|binding| {
                    let has_callable_formal =
                        module.machine(binding.machine).is_some_and(|machine| {
                            machine.parameters.iter().any(|parameter| {
                                matches!(
                                    parameter.scalar_type,
                                    semantic_vocabulary::ScalarType::Callable(_)
                                )
                            })
                        });
                    (has_callable_formal, binding)
                })
                .collect();
            if selected_bindings.len() > 1
                && !selected_bindings.is_sorted_by_key(|&(has_callable_formal, binding)| {
                    (has_callable_formal, binding.boundary, binding.machine)
                })
            {
                selected_bindings.sort_unstable_by_key(|&(has_callable_formal, binding)| {
                    (has_callable_formal, binding.boundary, binding.machine)
                });
            }
            for (_, binding) in selected_bindings {
                if !is_invoked(binding.machine, &invoked_dense, &invoked_overflow) {
                    let sub = reach_from(binding.machine)?;
                    reached.extend(sub.boundaries);
                    if !sub.reached_machines.is_empty() {
                        mark_invoked(
                            &sub.reached_machines,
                            &mut invoked_dense,
                            &mut invoked_overflow,
                        );
                    }
                }
            }
        }
        reached.extend(selected_requirements.iter().copied());
        if reached.len() > 1 {
            if !reached.is_sorted() {
                reached.sort_unstable();
            }
            reached.dedup();
        }
        let selected = terminal_semantics::logical_providers::ClosedLogicalProviders::select(
            module, program, target, &reached,
        )
        .map_err(|error| {
            vec![
                Diagnostic::error(error.diagnostic(module))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        let mut next = Vec::new();
        for provider in selected.providers() {
            // A receiving compilation reaches the independent requirement. Its supplier
            // closes the implementation in the supplier's own artifact.
            if provider.choice.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent
            {
                continue;
            }
            for row in &provider.rows {
                let terminal_semantics::logical_providers::LogicalRealization::Checked(positions) =
                    &row.realization
                else {
                    // Sealed physical operations have no Omega body to traverse.
                    continue;
                };
                for &position in positions {
                    let candidate = &module.interfaces.provider_candidates[position];
                    next.push(CallableBoundaryImplementation {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                    });
                }
            }
        }
        if let Some(support) = numeric_support
            && support.target == target
        {
            for &boundary in &reached {
                let Some(declaration) = module.boundary_machine(boundary) else {
                    continue;
                };
                if !declaration.declaration.as_ref().is_some_and(|callable| {
                    callable.execution == terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                }) {
                    continue;
                }
                let Some(requirement) = module.identities.text(declaration.identity) else {
                    continue;
                };
                if let Some(
                    language_core::float_operations::NumericOperationSupport::CheckedMachine(
                        expected,
                    ),
                ) = support.support_for(requirement)
                {
                    let (_, candidate) =
                            terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                                module, boundary, expected,
                            )
                            .map_err(|reason| {
                                vec![Diagnostic::error(format!(
                                    "canonical float operation `{requirement}` on target `{target}` requires checked machine `{}`: {reason}",
                                    expected.machine
                                )).with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)]
                            })?;
                    next.push(CallableBoundaryImplementation {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                    });
                }
            }
        }
        if next.len() > 1 {
            if !next.is_sorted() {
                next.sort_unstable();
            }
            next.dedup();
        }
        if next
            .windows(2)
            .any(|pair| pair[0].boundary == pair[1].boundary)
        {
            return Err(vec![
                Diagnostic::error(
                    "chosen provider has competing exact bodies for one boundary application",
                )
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]);
        }
        if next == bindings {
            return Ok(ClosedLogicalProviderReach {
                entry: entry_roots.first().copied(),
                selected_requirements: selected_requirements.to_vec(),
                selection: selected,
                bindings,
            });
        }
        if !sorted_subset_of(&bindings, &next) {
            return Err(vec![
                Diagnostic::error(
                    "provider demand changed an already selected exact boundary body",
                )
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]);
        }
        bindings = next;
    }
}

fn sorted_subset_of<T: Ord>(previous: &[T], next: &[T]) -> bool {
    if previous.len() > next.len() {
        return false;
    }
    let mut next_idx = 0usize;
    for item in previous {
        while next_idx < next.len() && &next[next_idx] < item {
            next_idx += 1;
        }
        if next.get(next_idx) != Some(item) {
            return false;
        }
        next_idx += 1;
    }
    true
}

/// Install the checked bodies the source chose for this interpreter invocation.
/// Physical backings and independently produced components require their own admission.
pub fn admit_interpreted_providers(
    artifact: terminal_codec::TerminalExecutionView<'_>,
    target: Option<&str>,
) -> Result<crate::AdmittedProviderSelections, Vec<Diagnostic>> {
    use semantic_vocabulary::source_selections::CompositionMode;
    use terminal_semantics::logical_providers::LogicalRealization;
    let module = artifact.module();
    let mut selections = Vec::new();
    if let Some(target) = target
        && module
            .interfaces
            .provider_selections
            .iter()
            .any(|row| row.target == target)
    {
        let Some(semantic_vocabulary::TargetMachineCallable::Machine(entry)) = module.entry else {
            return Err(vec![
                Diagnostic::error("an interpreted Build requires a checked machine entry")
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]);
        };
        let closure = ProviderReach::with_identity(module, artifact.identity()).close(
            target,
            Some(entry),
            &[],
        )?;
        for provider in closure.selection().providers() {
            let name = module
                .identities
                .text(provider.choice.provider_declaration)
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("interpreter provider lost its declaration")
                            .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                    ]
                })?;
            if provider.choice.composition_mode == CompositionMode::Independent {
                return Err(vec![
                    Diagnostic::error(format!(
                        "interpreter provider `{name}` requires an admitted independent component"
                    ))
                    .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
                ]);
            }
            for row in &provider.rows {
                let LogicalRealization::Checked(positions) = &row.realization else {
                    return Err(
                        vec![Diagnostic::error(format!(
                        "interpreter provider `{name}` has no admitted external backing for `{}`",
                        row.requirement
                    )).with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)],
                    );
                };
                for &position in positions {
                    let candidate = &module.interfaces.provider_candidates[position];
                    let identity =
                        module
                            .identities
                            .text(candidate.provider_identity)
                            .ok_or_else(|| {
                                vec![Diagnostic::error(
                                "interpreter provider lost its checked implementation identity",
                            ).with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid)]
                            })?;
                    selections.push(crate::ProviderInstallationSelection {
                        boundary: candidate.boundary,
                        candidate: candidate.candidate,
                        provider_declaration: name.to_owned(),
                        provider_identity: identity.to_owned(),
                    });
                }
            }
        }
        if selections.len() > 1 {
            if !selections.is_sorted() {
                selections.sort_unstable();
            }
            selections.dedup();
        }
    }
    crate::admit_provider_execution_installation(artifact, &selections).map_err(|error| {
        vec![
            Diagnostic::error(format!("interpreter provider installation: {error:?}"))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
        ]
    })
}
