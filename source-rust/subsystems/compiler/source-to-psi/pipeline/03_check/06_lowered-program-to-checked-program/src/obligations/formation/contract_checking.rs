// Orchestrates whole-module contract formation (`ContractCheckingScope`) and
// exposes immutable formed-module views (`FormedModule`) to inference and discharge.

use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::TerminalModule;

use super::checking::module;
use super::clause_applications;

/// Contract formation may search for proofs. Checking existing evidence uses
/// only scratch space while this scope holds the declarations exclusively.
pub(crate) struct CarriedPreparedAnalyses {
    pub(crate) analyses: terminal_semantics::ReusableModuleAnalyses,
    pub(crate) provider_candidates_len: usize,
    pub(crate) closed_conformances_len: usize,
}

pub struct ContractCheckingScope<'a> {
    reuse_refinements: Option<Box<[bool]>>,
    structures: Option<crate::MachineStructures>, // Per-machine inference inputs, taken at discharge.
    reusable_analyses: Option<CarriedPreparedAnalyses>, // Warm `ModuleAnalyses` from write-frame/shape validation with matching provisional table lengths.
    elaboration: &'a mut terminal_check_tables::program::Elaboration, // Exclusive borrow ensures no unsynchronized edits while a `FormedModule` view is live.
}

fn denied_domain_cast(
    elaboration: &terminal_check_tables::program::Elaboration,
    denied: terminal_semantics::DeniedEstablishment,
) -> Refusal {
    let domain = elaboration
        .domain_sources
        .get(denied.domain)
        .map(|source| source.label.clone())
        .unwrap_or_else(|| format!("domain {}", denied.domain.get()).into_boxed_str());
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
        .unwrap_or_else(|| format!("domain {}", denied.domain.get()).into_boxed_str());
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

fn structural_qualification_refusal(
    elaboration: &terminal_check_tables::program::Elaboration,
    error: terminal_semantics::structural_qualifications::StructuralQualificationError,
) -> Refusal {
    use terminal_semantics::structural_qualifications::QualificationViolation;
    if let Some(violation) = error.violation {
        return match violation {
            QualificationViolation::Establishment(denied) => {
                denied_domain_cast(elaboration, denied)
            }
            QualificationViolation::FreshContent(denied) => fresh_content_cast(elaboration, denied),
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
}

#[cfg(any(test, feature = "test-support"))]
pub fn prepare_contract_checking<'source>(
    elaboration: &'source mut terminal_check_tables::program::Elaboration,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<ContractCheckingScope<'source>> {
    crate::nominal_calls::validate(elaboration)?;
    prepare_contract_checking_collecting(
        elaboration,
        None,
        None,
        activity,
        &mut Vec::new(),
        &crate::reports::slow_check::SlowCheckMonitor::disabled(),
    )
}

/// The caller validates nominal calls before entering contract formation.
pub(crate) fn prepare_contract_checking_collecting<'source>(
    elaboration: &'source mut terminal_check_tables::program::Elaboration,
    pass_one_reuse: Option<&crate::PassOneMachineReuse>,
    retained_analyses: Option<(terminal_semantics::ReusableModuleAnalyses, Box<[usize]>)>,
    activity: &mut crate::ProofSearchActivity,
    further: &mut Vec<Refusal>,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Checked<ContractCheckingScope<'source>> {
    let _phase = monitor.phase("prepare_contract_checking");
    crate::theorems::validate_parameters(&elaboration.module)?;
    crate::theorems::finalize_citations(&mut elaboration.module, activity)?;
    crate::theorems::check_evidence_field_citations(
        &elaboration.module,
        &elaboration.tables.evidence_field_citations,
        activity,
    )?;
    // Only the accepted closure enters Pass 2. apply_closure edits bodies,
    // checking tables and suspension frontiers, leaving declaration namespaces
    // and the callable catalog intact. Reject misaligned reuse at this boundary.
    let pass_one_reuse = pass_one_reuse.filter(|reuse| {
        let machines = &elaboration.module.machines;
        reuse.machine_count() == machines.len()
            && reuse.changed_cfg_or_non_scalar.len() == machines.len()
            && machines
                .iter()
                .enumerate()
                .all(|(slot, machine)| usize::try_from(machine.id.get() - 1) == Ok(slot))
    });
    let reuse_refinements = pass_one_reuse.map(|reuse| {
        elaboration
            .module
            .execution
            .callables
            .descriptors
            .iter()
            .map(|descriptor| {
                let slot = (descriptor.machine.get() - 1) as usize;
                reuse.machine_changed(slot) == Some(false)
                    && reuse.changed_cfg_or_non_scalar.get(slot) == Some(&false)
                    && descriptor.refinement_evidence.len()
                        == descriptor.refinement_obligations.len()
            })
            .collect()
    });
    let skip_unchanged_non_scalar = pass_one_reuse.is_some_and(|reuse| {
        reuse
            .changed_cfg_or_non_scalar
            .iter()
            .all(|&changed| !changed)
    });
    let should_recheck = |slot: usize| {
        !pass_one_reuse.is_some_and(|reuse| reuse.machine_changed(slot) == Some(false))
    };
    let bodies = if elaboration.requirements.is_empty() {
        elaboration
            .module
            .machines
            .iter()
            .enumerate()
            .filter(|(slot, _)| should_recheck(*slot))
            .map(|(_, machine)| machine.id)
            .collect::<Vec<_>>()
    } else {
        let mut requirements = elaboration.requirements.clone();
        if requirements.len() > 1 && !requirements.is_sorted() {
            requirements.sort_unstable();
        }
        elaboration
            .module
            .machines
            .iter()
            .enumerate()
            .filter(|(slot, machine)| {
                requirements.binary_search(&machine.id).is_err() && should_recheck(*slot)
            })
            .map(|(_, machine)| machine.id)
            .collect::<Vec<_>>()
    };
    // Expose prepared provider candidates during qualification validation so
    // BoundaryRequirement establishment routes recognize declared conformers
    // before static_contracts::publish finalizes the canonical candidate table.
    let formation_result = elaboration.with_provisional_provider_candidates(|elaboration| {
        let active_provider_candidates_len =
            elaboration.module.interfaces.provider_candidates.len();
        let active_closed_conformances_len = elaboration
            .module
            .proofs
            .closed_conformance_applications
            .len();
        // The structural judgment below reads the membership facts this scalar
        // judgment proves for the same unedited module and bodies.
        let memberships = {
            let _sub = monitor.phase("prepare_contract_checking/scalar_qualifications");
            terminal_semantics::scalar_qualifications::validate_for_bodies_keeping_memberships(
                &elaboration.module,
                &bodies,
            )
        };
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
                    return Err(Err(crate::refusal(
                        RefusalReason::ForeignIdentity,
                        elaboration
                            .module
                            .machines
                            .first()
                            .map(|machine| machine.id)
                            .unwrap_or_else(|| {
                                MachineId::new(1).expect("one is a machine identity")
                            }),
                        Construct::Machine,
                        detail,
                    )));
                }
                memberships
            }
            Err(error) => {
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
                        return Err(Err(denied_domain_cast(elaboration, denied)));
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
                        return Err(Err(crate::refusal(
                            RefusalReason::Violation,
                            machine,
                            construct,
                            detail,
                        )));
                    }
                    // An issuer that never casts, or a machine that forges a routed
                    // result, breaks its own contract: a rejection of that body.
                    ScalarQualificationError::UnmetResultMembership { machine, detail } => {
                        return Err(Err(crate::refusal(
                            RefusalReason::Violation,
                            machine,
                            Construct::Machine,
                            &format!("domain guarantee on normal completion: {detail}"),
                        )));
                    }
                    ScalarQualificationError::NormalResultMembership { machine, detail } => (
                        machine.unwrap_or_else(fallback),
                        format!("domain guarantee on normal completion: {detail}"),
                    ),
                    ScalarQualificationError::MalformedMachine { machine, detail } => (
                        machine,
                        format!("invalid declared scalar qualifications: {detail}"),
                    ),
                    other @ ScalarQualificationError::MalformedStructuralFoundation(_)
                    | other @ ScalarQualificationError::MalformedProposition(_)
                    | other @ ScalarQualificationError::MalformedScalarReturnFoundation { .. } => (
                        fallback(),
                        format!("invalid declared scalar qualifications: {other:?}"),
                    ),
                };
                return Err(Err(crate::refusal(
                    RefusalReason::ForeignIdentity,
                    machine,
                    Construct::Machine,
                    &detail,
                )));
            }
        };
        // Both checks read the same module and nominal calls. Run generic-shape
        // validation FIRST while consuming `memberships` (so scalar membership
        // tables drop before operation-permission closures allocate rows), then
        // validate write frames against those warm analyses without evicting
        // `BorrowedStorage` descriptor rows needed by `finish_discharge`.
        let mut shared_analyses = match retained_analyses {
            Some((reusable, dirty)) => {
                terminal_semantics::ModuleAnalyses::from_reusable(
                    &elaboration.module,
                    reusable,
                    &dirty,
                )
                .ok()
                .or_else(|| terminal_semantics::ModuleAnalyses::new(&elaboration.module).ok())
            }
            None => terminal_semantics::ModuleAnalyses::new(&elaboration.module).ok(),
        }
        .map(|analyses| analyses.with_nominal_calls(&elaboration.nominal_calls));
        if let Some(analyses) = shared_analyses.as_mut()
            && elaboration.module.machines.len() > 16_384
            && analyses.tiles().get(0).is_none()
        {
            analyses.prepare_tiles(worker_budget::current_workers() > 1);
        }
        let shape_result = {
            use terminal_semantics::structural_qualifications::validate_generic_shape_consuming;
            let generic_shape_result = if skip_unchanged_non_scalar {
                drop(memberships);
                Ok(())
            } else {
                let _sub = monitor.phase("prepare_contract_checking/structural_qualifications");
                // The static conformance questions bind exact lowered members.
                // Only an inventory may check them as independent requirement roots.
                let mut review_members = Vec::new();
                if elaboration.purpose
                    == terminal_check_tables::program::PublicationPurpose::PackageReview
                    && elaboration.module.entry.is_none()
                {
                    for question in &elaboration.static_conformances {
                        if let Some(provider) = &question.provider
                            && let terminal_check_tables::contracts::StaticImplementation::Machine(
                                body,
                            ) = question.implementation
                        {
                            review_members.push((provider.boundary, body));
                        }
                    }
                }
                let changed_non_scalar = shared_analyses
                    .as_ref()
                    .and(pass_one_reuse)
                    .map(|reuse| reuse.changed_cfg_or_non_scalar.as_ref());
                validate_generic_shape_consuming(
                    memberships,
                    shared_analyses.as_mut(),
                    &elaboration.static_reach_parameters,
                    &elaboration.witness_boundary_conformances,
                    &elaboration.private_helpers,
                    &review_members,
                    changed_non_scalar,
                )
            };
            match generic_shape_result {
                Ok(()) if pass_one_reuse.is_some() => Ok(Ok(())),
                Ok(()) => {
                    let _sub = monitor.phase("prepare_contract_checking/formation_module");
                    Ok(module(
                        &elaboration.module,
                        &elaboration.predicate_sources,
                        activity,
                    ))
                }
                Err(errors) => Err(Ok(errors)),
            }
        };
        let write_frames_res = if skip_unchanged_non_scalar || shape_result.is_err() {
            Ok(())
        } else {
            let _sub = monitor.phase("prepare_contract_checking/write_frames");
            if let Some(analyses) = shared_analyses.as_mut() {
                terminal_semantics::borrowed_storage::validate_write_frames_for_machines_with_analyses(
                    analyses,
                    pass_one_reuse.map(|reuse| reuse.changed_cfg_or_non_scalar.as_ref()),
                )
            } else {
                terminal_semantics::borrowed_storage::validate_write_frames(&elaboration.module)
            }
        };
        let reusable_analyses = if shape_result.is_ok() && write_frames_res.is_ok() {
            shared_analyses.map(|analyses| CarriedPreparedAnalyses {
                analyses: analyses.into_reusable(),
                provider_candidates_len: active_provider_candidates_len,
                closed_conformances_len: active_closed_conformances_len,
            })
        } else {
            None
        };
        match shape_result {
            Ok(formed) => Ok((formed, write_frames_res, reusable_analyses)),
            Err(error) => Err(error),
        }
    });
    let (formation_result, write_frames_result, reusable_analyses) = match formation_result {
        Ok((formed, write_frames_res, reusable_analyses)) => {
            (Ok(formed), write_frames_res, reusable_analyses)
        }
        Err(Err(refusal)) => return Err(refusal),
        Err(Ok(errors)) => (Err(errors), Ok(()), None),
    };
    formation_result.map_err(|errors| {
        let mut iter = errors
            .into_iter()
            .map(|error| structural_qualification_refusal(elaboration, error));
        let first = iter.next().expect("validate_all returned non-empty errors");
        further.extend(iter);
        first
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
    write_frames_result.map_err(|error| {
        Refusal::at(
            RefusalReason::ForeignIdentity,
            error
                .machine
                .map_or(terminal_check_tables::RefusalSite::Program, Into::into),
            error.detail,
        )
    })?;
    // Every later stage can add logical requirements or guarantees. The
    // instructions, storage paths, descriptor signatures and write frames
    // used to locate a read or write are already fixed here.
    let tables = &elaboration.tables.machines;
    // Record the machine domain without constructing every graph, value
    // context and storage boundary before a single body can be discharged.
    let structures = tables.map(|_, _| std::sync::OnceLock::new());
    for (id, machine) in tables.iter() {
        for invocation in machine.invocations.values() {
            if let terminal_check_tables::edges::Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Machine(callee),
            ) = invocation.callee
                && tables.get(callee).is_none()
            {
                return Err(crate::refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    "a call names a machine past the module",
                ));
            }
        }
    }
    Ok(ContractCheckingScope {
        reuse_refinements,
        structures: Some(structures),
        reusable_analyses,
        elaboration,
    })
}

/// A proof preparation borrows this exact formed module. Only the formation
/// scope can construct the view, and its mutable edit methods cannot run
/// while a view is borrowed.
#[derive(Clone, Copy)]
pub(crate) struct FormedModule<'a> {
    pub(crate) structures: Option<&'a crate::MachineStructures>, // Present when formed via `ContractCheckingScope`; `None` for ad-hoc test views.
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
            structures: None,
            module,
            nominal_calls,
            schemas,
        }
    }

    pub(crate) fn analyses(self) -> crate::InferenceAnalyses<'a> {
        ContractCheckingScope::build_analyses(self.module, self.nominal_calls)
    }

    pub(crate) fn nominal_calls(self) -> &'a [terminal_psi::generic_calls::NominalCallType] {
        self.nominal_calls
    }

    pub(crate) fn source(self) -> &'a TerminalModule {
        self.module
    }
}

impl ContractCheckingScope<'_> {
    // Publishing crash routes or theorem citations updates contract facts
    // without changing the CFG or storage paths, so we drop only cached inputs
    // and checked join plans while keeping `structure` intact.
    fn discard_contract_facts_for_machine(&mut self, id: MachineId) {
        if let Some(structures) = &mut self.structures
            && let Some(Ok(row)) = structures
                .get_mut(id)
                .and_then(std::sync::OnceLock::get_mut)
        {
            row.inputs.take();
            row.structure.join_plan.discard_checked();
        }
    }

    pub(crate) fn build_analyses<'m>(
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    ) -> crate::InferenceAnalyses<'m> {
        terminal_semantics::ModuleAnalyses::new(module)
            .map(|analyses| analyses.with_nominal_calls(nominal_calls))
    }

    pub(crate) fn formed(&self) -> FormedModule<'_> {
        FormedModule {
            structures: self.structures.as_ref(),
            module: &self.elaboration.module,
            nominal_calls: &self.elaboration.nominal_calls,
            schemas: &self.elaboration.static_schemas,
        }
    }

    pub(crate) fn source(&self) -> &terminal_check_tables::program::Elaboration {
        self.elaboration
    }

    pub(crate) fn publish_crash_routes(
        &mut self,
        id: MachineId,
        routes: Vec<terminal_psi::CrashRouteBucket>,
        incoming: &crate::effects::crashes::IncomingCalls,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        let mut invalidated = incoming.caller_machines(&self.elaboration.module);
        invalidated.push(id);
        if invalidated.len() > 1 {
            if !invalidated.is_sorted() {
                invalidated.sort_unstable();
            }
            invalidated.dedup();
        }
        crate::effects::crashes::publish_routes(self.elaboration, id, routes, incoming, activity)?;
        self.reuse_refinements = None;
        for machine in invalidated {
            self.discard_contract_facts_for_machine(machine);
        }
        Ok(())
    }

    pub(crate) fn into_prepared_parts(
        self,
    ) -> (
        Option<crate::MachineStructures>,
        Option<CarriedPreparedAnalyses>,
    ) {
        (self.structures, self.reusable_analyses)
    }

    pub(crate) fn finalize_callable_refinements(
        &mut self,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        // `finalize_callable_refinements` only attaches proof evidence records to
        // callable descriptors; `finalize_citations` only updates erased proof
        // arguments on the machines that own theorem citations.
        if !self.elaboration.module.proofs.theorem_citations.is_empty() {
            let mut cited_machines: Vec<MachineId> = self
                .elaboration
                .module
                .proofs
                .theorem_citations
                .iter()
                .map(|row| row.machine)
                .collect();
            if cited_machines.len() > 1 {
                if !cited_machines.is_sorted() {
                    cited_machines.sort_unstable();
                }
                cited_machines.dedup();
            }
            for machine in cited_machines {
                self.discard_contract_facts_for_machine(machine);
            }
        }
        if let Some(retained) = &self.reuse_refinements {
            crate::refinement::finalize_descriptors(
                &mut self.elaboration.module,
                activity,
                retained,
            )?;
        } else {
            crate::finalize_callable_refinements(&mut self.elaboration.module, activity)?;
        }
        crate::theorems::finalize_citations(&mut self.elaboration.module, activity)
    }

    // Kept private to contract checking. No caller can obtain a
    // mutable declaration borrow from a successfully formed scope.
    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn checking(
        &mut self,
    ) -> (
        FormedModule<'_>,
        &mut terminal_check_tables::CheckTables,
        &terminal_check_tables::CheckingRows<
            MachineId,
            terminal_check_tables::program::MachineSources,
        >,
        &[MachineId],
    ) {
        // Test consumers may replace value or edge rows when constructing
        // malformed inputs. Those tables must form their own proof context.
        self.structures = None;
        (
            FormedModule {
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
