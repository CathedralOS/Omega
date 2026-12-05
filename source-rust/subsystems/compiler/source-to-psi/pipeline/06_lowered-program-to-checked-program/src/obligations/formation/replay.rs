//! Whole-module replay preparation (`ReplayScope`) and borrowed formed-module
//! views (`FormedModule`) shared across inference and discharge.

use std::collections::BTreeSet;

use semantic_vocabulary::{MachineId, Proposition};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::TerminalModule;

use super::checking::module;
use super::clause_applications;

/// An explicit formation entrance may search; replay itself must not. The
/// exclusive borrow prevents callers from editing declarations while this
/// scope is live. Replay mutates checking scratch only. Normal inference
/// uses the two private publishers that form a proposed contract before
/// changing it; no admission token is persisted.
pub struct ReplayScope<'a> {
    pub(crate) changed_contracts: arena::IdSet<MachineId>,
    callers: arena::IdTable<MachineId, Vec<MachineId>>,
    pub(crate) private_call_sites: Option<std::sync::Arc<crate::entry_inputs::CallSites>>,
    structures: Option<crate::MachineStructures>,
    reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>,
    invalidated_analyses: Vec<usize>,
    elaboration: &'a mut terminal_check_tables::program::Elaboration,
    pub(crate) inferred_calls: crate::entry_inputs::InferredCalls,
    pub(crate) inferred_results: Vec<(MachineId, u32, terminal_psi::ContractClause)>,
}

fn denied_domain_cast(
    elaboration: &terminal_check_tables::program::Elaboration,
    denied: terminal_semantics::DeniedEstablishment,
) -> Refusal {
    let domain = elaboration
        .domain_sources
        .get(denied.domain)
        .map(|source| source.label.clone())
        .unwrap_or_else(|| format!("domain {}", denied.domain.get()));
    crate::refusal(
        RefusalReason::Violation,
        denied.machine,
        Construct::Edge(denied.edge),
        &format!(
            "this cast adds {domain} in a machine that is not one of the domain's \
             establishment routes, and its input has no retained membership to forward"
        ),
    )
}

/// Every content-bearing domain is authority: a cast can transfer existing
/// content under a proved law but never introduce it
/// (`wiki/spec/resources/authority.md#external-roots-and-issuance`).
fn fresh_content_cast(
    elaboration: &terminal_check_tables::program::Elaboration,
    denied: terminal_semantics::DeniedEstablishment,
) -> Refusal {
    let domain = elaboration
        .domain_sources
        .get(denied.domain)
        .map(|source| source.label.clone())
        .unwrap_or_else(|| format!("domain {}", denied.domain.get()));
    crate::refusal(
        RefusalReason::Violation,
        denied.machine,
        Construct::Edge(denied.edge),
        &format!(
            "fresh content needs an authorized introduction: this cast adds {domain}, \
             which carries content, and no conservation law of this machine transfers \
             it; take the value from an admitted provider of the domain or an \
             installed entry parameter"
        ),
    )
}

pub fn prepare_replay<'source>(
    elaboration: &'source mut terminal_check_tables::program::Elaboration,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<ReplayScope<'source>> {
    crate::nominal_calls::validate(elaboration)?;
    crate::calls::content_summaries::infer(elaboration)?;
    crate::theorems::validate_parameters(&elaboration.module)?;
    crate::theorems::finalize_citations(&mut elaboration.module, activity)?;
    crate::theorems::check_evidence_field_citations(
        &elaboration.module,
        &elaboration.tables.evidence_field_citations,
        activity,
    )?;
    let requirements = elaboration
        .requirements
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    let bodies = elaboration
        .module
        .machines
        .iter()
        .filter(|machine| !requirements.contains(&machine.id))
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    // Expose prepared provider candidates during qualification validation so
    // BoundaryRequirement establishment routes recognize declared conformers
    // before static_contracts::publish finalizes the canonical candidate table.
    let saved_provider_candidates =
        std::mem::take(&mut elaboration.module.interfaces.provider_candidates);
    let saved_closed_conformances = elaboration
        .module
        .proofs
        .closed_conformance_applications
        .len();
    elaboration
        .module
        .proofs
        .closed_conformance_applications
        .extend(elaboration.witness_boundary_conformances.iter().cloned());
    if saved_provider_candidates.is_empty() {
        elaboration
            .module
            .interfaces
            .provider_candidates
            .extend(elaboration.provider_candidate_intents.iter().cloned());
        for question in &elaboration.static_conformances {
            let Some(source) = &question.provider else {
                continue;
            };
            let terminal_check_tables::contracts::StaticImplementation::Machine(candidate) =
                question.implementation
            else {
                continue;
            };
            let Some(boundary) = elaboration.module.boundary_machine(source.boundary) else {
                continue;
            };
            let requirement = boundary.identity;
            let callable = elaboration
                .module
                .machine(candidate)
                .and_then(|m| m.declaration.as_ref())
                .map_or(terminal_psi::TerminalIdentityIndex::ABSENT, |d| d.callable);
            elaboration.module.interfaces.provider_candidates.push(
                terminal_psi::ProviderCandidateConformance {
                    boundary: source.boundary,
                    requirement_identity: requirement,
                    source_requirement_identity: requirement,
                    declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                    receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                    receiving_region_arguments: Vec::new(),
                    provider_identity: source.declaration.identity(),
                    provider_declaration: source.declaration.clone(),
                    candidate_identity: callable,
                    source_candidate_identity: callable,
                    source_candidate_package_identity: None,
                    candidate,
                    signature: terminal_psi::ProviderSignature::empty(),
                    refinement: terminal_psi::ProviderRefinement::empty(),
                },
            );
        }
    } else {
        elaboration.module.interfaces.provider_candidates = saved_provider_candidates.clone();
    }
    // The structural judgment below reads the membership facts this scalar
    // judgment proves for the same unedited module and bodies.
    let memberships =
        terminal_semantics::scalar_qualifications::validate_for_bodies_keeping_memberships(
            &elaboration.module,
            &bodies,
        );
    let structural_result = memberships.map(|memberships| {
        (
            memberships,
            terminal_semantics::owned_structure::validate_intrinsic_claim_roots(
                &elaboration.module.types.structural_types,
            ),
        )
    });
    let memberships = match structural_result {
        Ok((memberships, intrinsic_roots)) => {
            if let Err(detail) = intrinsic_roots {
                elaboration.module.interfaces.provider_candidates = saved_provider_candidates;
                elaboration
                    .module
                    .proofs
                    .closed_conformance_applications
                    .truncate(saved_closed_conformances);
                return Err(crate::refusal(
                    RefusalReason::ForeignIdentity,
                    elaboration
                        .module
                        .machines
                        .first()
                        .map(|machine| machine.id)
                        .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
                    Construct::Machine,
                    detail,
                ));
            }
            memberships
        }
        Err(error) => {
            elaboration.module.interfaces.provider_candidates = saved_provider_candidates;
            elaboration
                .module
                .proofs
                .closed_conformance_applications
                .truncate(saved_closed_conformances);
            let fallback = || {
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity"))
            };
            use terminal_semantics::scalar_qualifications::ScalarQualificationError;
            let (machine, detail) = match error {
                ScalarQualificationError::DeniedEstablishment(denied) => {
                    return Err(denied_domain_cast(elaboration, denied));
                }
                ScalarQualificationError::UnmetInputMembership {
                    machine,
                    site,
                    detail,
                } => {
                    let construct = match site {
                        terminal_psi::CallSite::Operation(operation) => {
                            Construct::Operation(operation)
                        }
                        terminal_psi::CallSite::Edge(edge) => Construct::Edge(edge),
                    };
                    return Err(crate::refusal(
                        RefusalReason::Violation,
                        machine,
                        construct,
                        detail,
                    ));
                }
                // An issuer that never casts, or a machine that forges a routed
                // result, breaks its own contract: a rejection of that body.
                ScalarQualificationError::UnmetResultMembership { machine, detail } => {
                    return Err(crate::refusal(
                        RefusalReason::Violation,
                        machine,
                        Construct::Machine,
                        &format!("domain guarantee on normal completion: {detail}"),
                    ));
                }
                ScalarQualificationError::NormalResultMembership { machine, detail } => (
                    machine.unwrap_or_else(fallback),
                    format!("domain guarantee on normal completion: {detail}"),
                ),
                ScalarQualificationError::MalformedMachine { machine, detail } => (
                    machine,
                    format!("invalid declared scalar qualifications: {detail}"),
                ),
                other => (
                    fallback(),
                    format!("invalid declared scalar qualifications: {other:?}"),
                ),
            };
            return Err(crate::refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                &detail,
            ));
        }
    };
    // A record formal, result or field in a domain is a contract of the
    // lowered form, judged here before anything is inferred from it.
    use terminal_semantics::structural_qualifications::validate_generic_shape_with_memberships;
    let generic_shape_result =
        validate_generic_shape_with_memberships(&memberships, &elaboration.static_reach_parameters);
    drop(memberships);
    let formation_result = match generic_shape_result {
        Ok(()) => Ok(module(
            &elaboration.module,
            &elaboration.predicate_sources,
            activity,
        )),
        Err(error) => Err(error),
    };
    elaboration.module.interfaces.provider_candidates = saved_provider_candidates;
    elaboration
        .module
        .proofs
        .closed_conformance_applications
        .truncate(saved_closed_conformances);
    formation_result.map_err(|error| {
        use terminal_semantics::structural_qualifications::QualificationViolation;
        if let Some(violation) = error.violation {
            return match violation {
                QualificationViolation::Establishment(denied) => {
                    denied_domain_cast(elaboration, denied)
                }
                QualificationViolation::FreshContent(denied) => {
                    fresh_content_cast(elaboration, denied)
                }
                QualificationViolation::RoutedWrite { machine, operation, domain } => {
                    let label = elaboration.module.structural_domain(domain)
                        .and_then(|row| elaboration.domain_sources.get(row.semantic_domain))
                        .map(|source| source.label.clone())
                        .unwrap_or_else(|| format!("structural domain {}", domain.get()));
                    crate::refusal(
                        RefusalReason::Violation,
                        machine,
                        Construct::Operation(operation),
                        &format!(
                            "this statement changes, or lends for change, part of a value that carries \
                             {label} in a machine that is not one of the domain's establishment routes: only \
                             a machine the domain's declaration names may change such a value and keep \
                             the domain on it",
                        ),
                    )
                }
                QualificationViolation::Conservation {
                    machine,
                    obligation,
                } => crate::unproved_conservation(machine, obligation, error.detail),
                QualificationViolation::Operation { machine, operation } => crate::refusal(
                    RefusalReason::Violation,
                    machine,
                    Construct::Operation(operation),
                    error.detail,
                ),
                QualificationViolation::Block { machine, block } => crate::refusal(
                    RefusalReason::Violation,
                    machine,
                    Construct::Block(block),
                    error.detail,
                ),
            };
        }
        crate::refusal(
            RefusalReason::ForeignIdentity,
            error
                .machine
                .or_else(|| {
                    elaboration
                        .module
                        .machines
                        .first()
                        .map(|machine| machine.id)
                })
                .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
            Construct::Machine,
            &format!(
                "invalid declared structural qualifications: {}",
                error.detail
            ),
        )
    })??;
    clause_applications::check(
        &elaboration.module,
        &elaboration.clause_applications,
        activity,
    )?;
    // A caller may retain old contents only outside the callee's actual
    // writes. Check every published frame before summaries or knowledge can
    // use it. Low-level proof reconstruction still states a conditional
    // judgment; this whole-module route owns admission of those premises.
    terminal_semantics::borrowed_storage::validate_write_frames(&elaboration.module).map_err(
        |error| {
            Refusal::at(
                RefusalReason::ForeignIdentity,
                error
                    .machine
                    .map_or(terminal_check_tables::RefusalSite::Program, Into::into),
                error.detail,
            )
        },
    )?;
    // Every later stage can add logical requirements or guarantees. The
    // instructions, storage paths, descriptor signatures and write frames
    // used to locate a read or write are already fixed here.
    let tables = &elaboration.tables.machines;
    let form = |id, tables: &terminal_check_tables::MachineTables| {
        let machine = crate::terminal_machine(&elaboration.module.machines, id, id)?;
        crate::MachineStructure::new(machine, tables, &elaboration.module.types.structural_types)
            .map(|structure| crate::FormedMachine {
                structure: std::sync::Arc::new(structure),
                inputs: Default::default(),
            })
    };
    let structures = if worker_budget::current_workers() > 1 && tables.len() > 1 {
        use rayon::prelude::*;
        let rows: Vec<_> = (0..tables.len())
            .into_par_iter()
            .map(|slot| {
                let id = tables.identity_at(slot).expect("machine table position");
                (id, form(id, tables.get(id).expect("machine table row")))
            })
            .collect();
        arena::IdTable::from_rows(rows).expect("ordered machine table")
    } else {
        tables.map(form)
    };
    let mut callers = tables.map(|_, _| Vec::new());
    for (id, machine) in tables.iter() {
        for invocation in machine.invocations.values() {
            if let terminal_check_tables::edges::Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Machine(callee),
            ) = invocation.callee
            {
                let row = callers.get_mut(callee).ok_or_else(|| {
                    crate::refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Machine,
                        "a call names a machine past the module",
                    )
                })?;
                if row.last() != Some(&id) {
                    row.push(id);
                }
            }
        }
    }
    Ok(ReplayScope {
        private_call_sites: None,
        callers,
        changed_contracts: arena::IdSet::new(),
        structures: Some(structures),
        reusable_analyses: None,
        invalidated_analyses: Vec::new(),
        elaboration,
        inferred_calls: Default::default(),
        inferred_results: Vec::new(),
    })
}

/// A proof preparation borrows this exact formed module. Only the formation
/// scope can construct the view, and its mutable edit methods cannot run
/// while a view is borrowed.
#[derive(Clone, Copy)]
pub(crate) struct FormedModule<'a> {
    pub(crate) private_call_sites: Option<&'a crate::entry_inputs::CallSites>,
    pub(crate) structures: Option<&'a crate::MachineStructures>,
    module: &'a TerminalModule,
    nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
}

impl<'a> FormedModule<'a> {
    pub(crate) fn new(
        module: &'a TerminalModule,
        nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
        schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
    ) -> Self {
        Self {
            private_call_sites: None,
            structures: None,
            module,
            nominal_calls,
            schemas,
        }
    }

    pub(crate) fn analyses(self) -> crate::InferenceAnalyses<'a> {
        ReplayScope::build_analyses(self.module, self.nominal_calls, None, &[])
    }

    pub(crate) fn nominal_calls(self) -> &'a [terminal_psi::generic_calls::NominalCallType] {
        self.nominal_calls
    }

    pub(crate) fn source(self) -> &'a TerminalModule {
        self.module
    }
}

impl ReplayScope<'_> {
    pub(crate) fn callers_of(&self, machine: MachineId) -> &[MachineId] {
        self.callers.get(machine).map_or(&[], Vec::as_slice)
    }

    fn machine_slot(&self, id: MachineId) -> Option<usize> {
        let machines = &self.elaboration.module.machines;
        if let Ok(slot) = usize::try_from(id.get() - 1)
            && machines.get(slot).is_some_and(|machine| machine.id == id)
        {
            return Some(slot);
        }
        machines.iter().position(|machine| machine.id == id)
    }

    fn discard_contract_facts_for_machine(&mut self, id: MachineId) {
        if let Some(structures) = &mut self.structures
            && let Some(Ok(row)) = structures.get_mut(id)
        {
            row.inputs.take();
            row.structure.join_plan.discard_checked();
        }
        if self.reusable_analyses.is_some()
            && let Some(slot) = self.machine_slot(id)
        {
            self.invalidated_analyses.push(slot);
        }
    }

    pub(crate) fn take_reusable_analyses(
        &mut self,
    ) -> (
        Option<terminal_semantics::ReusableModuleAnalyses>,
        Vec<usize>,
    ) {
        let reusable = self.reusable_analyses.take();
        let mut invalidated = std::mem::take(&mut self.invalidated_analyses);
        invalidated.sort_unstable();
        invalidated.dedup();
        (reusable, invalidated)
    }

    pub(crate) fn put_reusable_analyses(
        &mut self,
        reusable: terminal_semantics::ReusableModuleAnalyses,
    ) {
        self.reusable_analyses = Some(reusable);
    }

    pub(crate) fn restore_reusable_analyses(
        &mut self,
        reusable: Option<terminal_semantics::ReusableModuleAnalyses>,
        invalidated: Vec<usize>,
    ) {
        self.reusable_analyses = reusable;
        self.invalidated_analyses.extend(invalidated);
    }

    pub(crate) fn build_analyses<'m>(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
        reusable: Option<terminal_semantics::ReusableModuleAnalyses>,
        invalidated: &[usize],
    ) -> crate::InferenceAnalyses<'m> {
        match reusable {
            Some(reusable) => {
                terminal_semantics::ModuleAnalyses::from_reusable(module, reusable, invalidated)
            }
            None => terminal_semantics::ModuleAnalyses::new(module),
        }
        .map(|analyses| analyses.with_nominal_calls(nominal_calls))
    }

    pub(crate) fn source(&self) -> &terminal_check_tables::program::Elaboration {
        self.elaboration
    }
    pub(crate) fn formed(&self) -> FormedModule<'_> {
        FormedModule {
            private_call_sites: self.private_call_sites.as_deref(),
            structures: self.structures.as_ref(),
            module: &self.elaboration.module,
            nominal_calls: &self.elaboration.nominal_calls,
            schemas: &self.elaboration.static_schemas,
        }
    }

    pub(crate) fn infer_inputs(
        &mut self,
        unreached: &mut crate::Unreached,
        inhabitation: &terminal_semantics::inhabitation::Inhabitation,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        crate::entry_inputs::infer(self, unreached, inhabitation, activity)
    }

    pub(crate) fn infer_results(
        &mut self,
        unreached: &mut crate::Unreached,
        inhabitation: &terminal_semantics::inhabitation::Inhabitation,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        crate::result_summaries::infer(self, unreached, inhabitation, activity, false)
    }

    pub(crate) fn infer_crash_routes(
        &mut self,
        unreached: &mut crate::Unreached,
        inhabitation: &terminal_semantics::inhabitation::Inhabitation,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        crate::crashes::infer(self, unreached, inhabitation, activity)
    }

    pub(crate) fn publish_crash_routes(
        &mut self,
        machine: MachineId,
        narrowing: crate::crashes::Narrowing,
        routes: Vec<terminal_psi::CrashRouteBucket>,
        incoming: &crate::crashes::IncomingCalls,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        // Crash route publication only updates `contract.crash_routes` and
        // caller `crash_continuations`. None of `MachineProofInputs`,
        // `JoinPlan`, or `ModuleAnalyses` depend on crash routes.
        crate::crashes::publish(
            self.elaboration,
            machine,
            narrowing,
            routes,
            incoming,
            activity,
        )
    }

    pub(crate) fn require(
        &mut self,
        callee: MachineId,
        predicate: Proposition,
        sites: &crate::entry_inputs::CallSites,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        // Adding a callee `requires` clause only changes the callee's entry
        // knowledge and any copied loop head that receives a new
        // `ScalarBlockInvariant`. Ordinary callers only gain a `CallRequirement`
        // obligation and keep their cached `MachineProofInputs` and `JoinPlan`.
        let changed = crate::entry_inputs::require(
            self.elaboration,
            &mut self.inferred_calls,
            &mut self.changed_contracts,
            callee,
            predicate,
            sites,
            activity,
        )?;
        for id in changed {
            self.discard_contract_facts_for_machine(id);
        }
        Ok(())
    }

    pub(crate) fn summarize_batch(
        &mut self,
        proposals: Vec<crate::result_summaries::ResultProposal>,
    ) -> Checked<()> {
        if proposals.is_empty() {
            return Ok(());
        }
        // This publisher also forms the complete replacement before use.
        // A machine's new result summary is observed only by its callers
        // (including itself if it is directly recursive). Deduplicate callers
        // across the wave so shared callers are invalidated once.
        let mut invalidated_callers: Vec<MachineId> = proposals
            .iter()
            .flat_map(|proposal| self.callers.get(proposal.machine).into_iter().flatten())
            .copied()
            .collect();
        invalidated_callers.sort_unstable();
        invalidated_callers.dedup();
        for caller in invalidated_callers {
            self.discard_contract_facts_for_machine(caller);
        }
        for proposal in proposals {
            let machine = proposal.machine;
            crate::result_summaries::publish(self.elaboration, proposal)?;
            if self
                .elaboration
                .module
                .identities
                .invocation_scope()
                .is_some()
            {
                let declaration =
                    crate::terminal_machine(&self.elaboration.module.machines, machine, machine)?;
                let (ordinal, added) = declaration
                    .ensures
                    .iter()
                    .enumerate()
                    .next_back()
                    .ok_or_else(|| {
                        crate::refusal(
                            terminal_check_tables::RefusalReason::ForeignIdentity,
                            machine,
                            terminal_check_tables::Construct::Machine,
                            "the checked result summary was not installed",
                        )
                    })?;
                self.inferred_results.push((
                    machine,
                    crate::position(ordinal, machine)?,
                    added.clone(),
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn into_inferred(
        self,
    ) -> (
        crate::entry_inputs::InferredCalls,
        Vec<(MachineId, u32, terminal_psi::ContractClause)>,
        Option<crate::MachineStructures>,
        Option<terminal_semantics::ReusableModuleAnalyses>,
        Vec<usize>,
    ) {
        (
            self.inferred_calls,
            self.inferred_results,
            self.structures,
            self.reusable_analyses,
            self.invalidated_analyses,
        )
    }

    pub(crate) fn finalize_callable_refinements(
        &mut self,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        // `finalize_callable_refinements` only attaches certificates to
        // callable descriptors; `finalize_citations` only updates erased proof
        // arguments on the machines that own theorem citations.
        let mut cited_machines: Vec<MachineId> = self
            .elaboration
            .module
            .proofs
            .theorem_citations
            .iter()
            .map(|row| row.machine)
            .collect();
        cited_machines.sort_unstable();
        cited_machines.dedup();
        for machine in cited_machines {
            self.discard_contract_facts_for_machine(machine);
        }
        crate::finalize_callable_refinements(&mut self.elaboration.module, activity)?;
        crate::theorems::finalize_citations(&mut self.elaboration.module, activity)
    }

    // Kept private to the replay implementation. No caller can obtain a
    // mutable declaration borrow from a successfully formed scope.
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn checking(
        &mut self,
    ) -> (
        FormedModule<'_>,
        &mut terminal_check_tables::CheckTables,
        &arena::IdTable<MachineId, terminal_check_tables::program::MachineSources>,
        &[MachineId],
    ) {
        // Test consumers may replace value or edge rows when constructing
        // malformed inputs. Those tables must form their own proof context.
        self.structures = None;
        (
            FormedModule {
                private_call_sites: None,
                structures: None,
                module: &self.elaboration.module,
                nominal_calls: &self.elaboration.nominal_calls,
                schemas: &self.elaboration.static_schemas,
            },
            &mut self.elaboration.tables,
            &self.elaboration.sources,
            &self.elaboration.requirements,
        )
    }
}
