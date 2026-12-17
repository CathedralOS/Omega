//! Finish one product target's source choices while the accepted source owns its declarations.
#[cfg(feature = "legacy-typed-trees")]
use super::explicit_build_requirements;
#[cfg(feature = "legacy-typed-trees")]
use crate::{AcceptedTerminalSource, SourcePublication};
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use provider_choice_inputs::NativeBuildSupply;
#[cfg(feature = "legacy-typed-trees")]
use provider_choice_inputs::ProviderSelection;
#[cfg(feature = "legacy-typed-trees")]
use semantic_vocabulary::BoundaryMachineId;
#[cfg(feature = "legacy-typed-trees")]
use std::sync::{Arc, Weak};

#[cfg(feature = "legacy-typed-trees")]
use super::SourceNativeBinding;
use super::SourceProviderDemand;

/// The source producer alone can attach an issued judgment and deployment to these facts.
/// The weak handle checks provenance without retaining trees for use by the receiver.
///
/// A consumer cannot rewrite a checked root roster while retaining its issuer.
///
/// ```compile_fail,E0616
/// use checked_program_to_psi::{SourceProviderDemand, SourceProviderFacts};
/// fn replace_roots(mut demand: SourceProviderFacts<SourceProviderDemand>) {
///     demand.facts = SourceProviderDemand::Unscoped { roots: Vec::new() };
/// }
/// ```
pub struct SourceProviderFacts<T> {
    #[cfg(feature = "legacy-typed-trees")]
    issuer: Weak<AcceptedTerminalSource>,
    target: Option<String>,
    facts: T,
}

impl<T> SourceProviderFacts<T> {
    #[cfg(feature = "legacy-typed-trees")]
    fn new(issuer: &Arc<AcceptedTerminalSource>, target: Option<&str>, facts: T) -> Self {
        Self {
            issuer: Arc::downgrade(issuer),
            target: target.map(str::to_owned),
            facts,
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    fn require_issuer(
        &self,
        publication: &SourcePublication,
        target: Option<&str>,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.target.as_deref() != target
            || !self
                .issuer
                .ptr_eq(&Arc::downgrade(publication.accepted_owner()?))
        {
            return Err(vec![
                Diagnostic::error(
                    "closed provider demand belongs to another source judgment or deployment",
                )
                .with_refusal_kind(diagnostics::PublicationRefusalKind::ForeignProviderDemand),
            ]);
        }
        Ok(())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn receive(
        self,
        publication: &SourcePublication,
        target: Option<&str>,
    ) -> Result<T, Vec<Diagnostic>> {
        self.require_issuer(publication, target)?;
        Ok(self.facts)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl SourceProviderFacts<SourceProviderDemand> {
    /// Seal these facts to the artifact the same source judgment published for this target.
    pub fn for_published_target(
        self,
        publication: &SourcePublication,
        target: &str,
    ) -> Result<super::PublishedTargetProviders, Vec<Diagnostic>> {
        let demand = self.receive(publication, Some(target))?;
        let artifact = publication.require_published()?;
        Ok(source_provider_publication::issue_target_provider_demand(
            artifact, target, demand,
        ))
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl SourcePublication {
    pub fn prepare_provider_demand(
        &self,
        target: Option<&str>,
        selections: &[ProviderSelection],
        native_supplies: &[NativeBuildSupply],
        review_package: bool,
        reach_policy: &semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
        numeric_support: Option<&language_core::float_operations::NumericTargetCapabilities>,
    ) -> Result<SourceProviderFacts<SourceProviderDemand>, Vec<Diagnostic>> {
        let accepted = self.accepted_owner()?;
        let module = accepted.module();
        let provider_reach = match self.require_published() {
            Ok(published) => psi_provider_selections::logical_reach::ProviderReach::with_identity(
                module,
                published.view().identity(),
            ),
            Err(_) => psi_provider_selections::logical_reach::ProviderReach::new(module),
        };
        let unsafe_services = accepted.unsafe_services()?;
        let imported_calls = if reach_policy.edges.is_empty() {
            Default::default()
        } else {
            accepted.dependency_calls()
        };
        let source_reach = psi_provider_selections::dependency_reach::SourceReach {
            policy: reach_policy,
            unsafe_services: &unsafe_services,
            imported_calls: &imported_calls,
        };
        let entry = match target {
            Some(target)
                if !(self.roster()?.entries.is_empty()
                    && module.interfaces.program_entry_contracts.is_empty()) =>
            {
                let contract =
                    module.program_entry_contract(target).map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::PublicationRefusalKind::MissingTargetEntry,
                        )]
                    })?;
                module.machine(contract.entry).ok_or_else(|| {
                    vec![
                        Diagnostic::error("selected target entry has no exact executable machine")
                            .with_refusal_kind(
                                diagnostics::PublicationRefusalKind::MissingTargetEntry,
                            ),
                    ]
                })?;
                Some(contract.entry)
            }
            _ => None,
        };
        let declared = accepted
            .boundary_requirements_declared()
            .map_err(|error| vec![error])?;
        let selected = explicit_build_requirements(&declared, selections, target);
        let Some(deployment) = target else {
            if !selected.is_empty() {
                return Err(declared
                    .iter()
                    .filter(|row| selected.binary_search(&row.boundary).is_ok())
                    .map(|row| {
                        Diagnostic::error(format!(
                            "boundary requirement `{}` requires an explicit deployment target",
                            row.name
                        ))
                        .with_refusal_kind(
                            diagnostics::PublicationRefusalKind::BoundaryRequiresExplicitTarget,
                        )
                    })
                    .collect());
            }
            let roots = self
                .roster()?
                .entries
                .iter()
                .map(|symbol| {
                    accepted.machine_of(*symbol).ok_or_else(|| {
                        vec![
                            Diagnostic::error("unscoped source lost its actual invocation root")
                                .with_refusal_kind(
                                    diagnostics::PublicationRefusalKind::MissingTargetEntry,
                                ),
                        ]
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            for &root in &roots {
                let _ = psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(root),
                    &[],
                    None,
                    source_reach,
                    psi_provider_selections::dependency_reach::Findings::Admission,
                )?;
            }
            return Ok(SourceProviderFacts::new(
                accepted,
                None,
                SourceProviderDemand::Unscoped { roots },
            ));
        };
        let mut demand_roots: Vec<semantic_vocabulary::MachineId> = entry.into_iter().collect();
        let mut seen_demand_roots = arena::IdSet::new();
        for &machine in &demand_roots {
            seen_demand_roots.insert(machine);
        }
        for &symbol in &self.roster()?.exported_machines {
            if let Some(machine) = accepted.machine_of(symbol)
                && seen_demand_roots.insert(machine)
            {
                demand_roots.push(machine);
            }
        }
        let closed = provider_reach.close_roots_with_numeric_support(
            deployment,
            &demand_roots,
            &selected,
            numeric_support,
        )?;
        // An installation may export a selected provider with no process entry. Check its
        // executable body as a root even when no ordinary entry calls it.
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
        let audit = review_package && !accepted.is_invocation();
        let mut admitted_paths = Vec::new();
        for root in roots {
            admitted_paths.extend(
                psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(root),
                    closed.bindings(),
                    Some(deployment),
                    source_reach,
                    if audit {
                        psi_provider_selections::dependency_reach::Findings::PackageAudit
                    } else {
                        psi_provider_selections::dependency_reach::Findings::Admission
                    },
                )?,
            );
        }
        let bindings =
            accepted.reached_native_bindings(deployment, native_supplies, closed.requirements());
        let review = audit.then(|| {
            accepted.source_package_review_requirements(
                deployment,
                native_supplies,
                &declared,
                closed.bindings().iter().map(|row| row.machine),
                admitted_paths,
            )
        });
        let mut labels: Vec<_> = declared
            .into_iter()
            .map(|row| (row.boundary, row.name))
            .collect();
        if labels.len() > 1 && !labels.is_sorted_by_key(|(boundary, _)| *boundary) {
            labels.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        Ok(SourceProviderFacts::new(
            accepted,
            target,
            SourceProviderDemand::Target {
                closed,
                labels,
                bindings,
                review,
            },
        ))
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl AcceptedTerminalSource {
    fn reached_native_bindings(
        &self,
        target: &str,
        supplies: &[NativeBuildSupply],
        reached: &[BoundaryMachineId],
    ) -> Vec<SourceNativeBinding> {
        if reached.is_empty() || supplies.is_empty() {
            return Vec::new();
        }
        let mut bindings = Vec::new();
        for supply in supplies
            .iter()
            .filter(|supply| supply.selection.target.canonical_name() == target)
        {
            let mut supplied_sources = arena::HandleSet::new();
            // Logical closure returns distinct boundaries in declaration order.
            for &boundary in reached {
                let Some(source) = self.closure().elaboration().boundaries.get(boundary) else {
                    continue;
                };
                let row = match supply.materialization_for(self.source(), *source) {
                    Ok(Some(row)) => row,
                    Ok(None) => continue,
                    Err(reason) => {
                        bindings.push(Err(reason));
                        continue;
                    }
                };
                if !supplied_sources.insert(*source) {
                    bindings.push(Err(
                        "Build native binding has competing exact boundary occurrences".into(),
                    ));
                    continue;
                }
                let callable = self
                    .module()
                    .boundary_machine(boundary)
                    .and_then(|row| self.module().identities.text(row.identity));
                bindings.push(if callable == Some(row.requirement_identity.as_str()) {
                    Ok(row)
                } else {
                    Err("native binding lost its checked requirement identity".into())
                });
            }
        }
        bindings
    }
}
