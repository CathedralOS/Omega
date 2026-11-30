//! A condition cannot justify arithmetic needed to state that condition.
//! Form declarations before their clauses enter proof knowledge. These local
//! logical observations have no runtime representation or transferable receipt;
//! every partial computation uses the ordinary scalar goal and proof kernel.

use terminal_semantics::content_transformations::declarations as content_guarantees;
mod clause_applications;
mod content_projections;

use std::borrow::Cow;
use std::cell::OnceCell;
use std::collections::BTreeSet;

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion as Version, MachineId,
    ObligationId, PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralCaseId, StructuralTypeId, ValueId,
};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::{
    MachineContract, StructuralAccess, StructuralTypeDeclaration, TerminalModule, ValueDeclaration,
};
use terminal_semantics::CanonicalScalarGoal;
use terminal_semantics::substitution::clauses::{ClauseBindings, substitute_clause};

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

pub fn prepare_replay<'source>(
    elaboration: &'source mut terminal_check_tables::program::Elaboration,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<ReplayScope<'source>> {
    crate::nominal_calls::validate(elaboration)?;
    crate::theorems::validate_parameters(&elaboration.module)?;
    crate::theorems::finalize_citations(&mut elaboration.module, activity)?;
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
    // The structural judgment below reads the membership facts this scalar
    // judgment proves for the same unedited module and bodies.
    let memberships =
        terminal_semantics::scalar_qualifications::validate_for_bodies_keeping_memberships(
            &elaboration.module,
            &bodies,
        )
        .map_err(|error| {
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
                    return denied_domain_cast(elaboration, denied);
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
                    return crate::refusal(RefusalReason::Violation, machine, construct, detail);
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
            crate::refusal(
                RefusalReason::ForeignIdentity,
                machine,
                Construct::Machine,
                &detail,
            )
        })?;
    // Declared linear leaves owe their claims even when the producer omitted
    // every claim row. Check that premise before following the supplied rows.
    terminal_semantics::owned_structure::validate_intrinsic_claim_roots(
        &elaboration.module.types.structural_types,
    )
    .map_err(|detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            elaboration
                .module
                .machines
                .first()
                .map(|machine| machine.id)
                .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity")),
            Construct::Machine,
            detail,
        )
    })?;
    // A record formal, result or field in a domain is a contract of the
    // lowered form, judged here before anything is inferred from it.
    use terminal_semantics::structural_qualifications::validate_generic_shape_with_memberships;
    validate_generic_shape_with_memberships(&memberships, &elaboration.static_reach_parameters)
        .map_err(|error| {
            use terminal_semantics::structural_qualifications::QualificationViolation;
            if let Some(violation) = error.violation {
                return match violation {
                    QualificationViolation::Establishment(denied) => {
                        denied_domain_cast(elaboration, denied)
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
        })?;
    module(
        &elaboration.module,
        &elaboration.predicate_sources,
        activity,
    )?;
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
    domain_sources: &'a arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
}

impl<'a> FormedModule<'a> {
    pub(crate) fn new(
        module: &'a TerminalModule,
        nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
        schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
        domain_sources: &'a arena::IdTable<
            semantic_vocabulary::DomainSemanticId,
            terminal_check_tables::program::DomainSource,
        >,
    ) -> Self {
        Self {
            private_call_sites: None,
            structures: None,
            module,
            nominal_calls,
            schemas,
            domain_sources,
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

    /// The authored name of a structural domain, for a diagnostic.
    pub(crate) fn domain_label(self, domain: semantic_vocabulary::StructuralDomainId) -> String {
        self.module
            .types
            .structural_domains
            .iter()
            .find(|row| row.id == domain)
            .and_then(|row| self.domain_sources.get(row.semantic_domain))
            .map(|source| source.label.clone())
            .unwrap_or_else(|| format!("structural domain {}", domain.get()))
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
        if let Some(slot) = self.machine_slot(id) {
            self.invalidated_analyses.push(slot);
        }
    }

    /// A contract can change the scalar facts of a borrowed slice, even across
    /// several calls. A copied loop head can also acquire a new invariant after
    /// its call became a jump. Recheck both against the new module.
    fn discard_contract_facts_for(&mut self, machine: MachineId) {
        if let Some(structures) = &mut self.structures {
            for &id in
                std::iter::once(&machine).chain(self.callers.get(machine).into_iter().flatten())
            {
                if let Some(Ok(row)) = structures.get_mut(id) {
                    row.inputs.take();
                    row.structure.join_plan.discard_checked();
                }
            }
        }
        let ids: Vec<MachineId> = std::iter::once(machine)
            .chain(self.callers.get(machine).into_iter().flatten().copied())
            .collect();
        for id in ids {
            if let Some(slot) = self.machine_slot(id) {
                self.invalidated_analyses.push(slot);
            }
        }
    }

    fn discard_contract_facts_for_callers(&mut self, machine: MachineId) {
        if let Some(structures) = &mut self.structures {
            for &id in self.callers.get(machine).into_iter().flatten() {
                if let Some(Ok(row)) = structures.get_mut(id) {
                    row.inputs.take();
                    row.structure.join_plan.discard_checked();
                }
            }
        }
        let ids: Vec<MachineId> = self
            .callers
            .get(machine)
            .into_iter()
            .flatten()
            .copied()
            .collect();
        for id in ids {
            if let Some(slot) = self.machine_slot(id) {
                self.invalidated_analyses.push(slot);
            }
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
            domain_sources: &self.elaboration.domain_sources,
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
        routes: Vec<terminal_psi::CrashRouteBucket>,
        incoming: &crate::crashes::IncomingCalls,
        activity: &mut crate::ProofSearchActivity,
    ) -> Checked<()> {
        self.discard_contract_facts_for(machine);
        crate::crashes::publish(self.elaboration, machine, routes, incoming, activity)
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

    pub(crate) fn summarize(
        &mut self,
        proposal: crate::result_summaries::ResultProposal,
    ) -> Checked<()> {
        // This publisher also forms the complete replacement before use.
        // A machine's new result summary is observed only by its callers
        // (including itself if it is directly recursive).
        let machine = proposal.machine;
        self.discard_contract_facts_for_callers(machine);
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
        let cited_machines: Vec<MachineId> = self
            .elaboration
            .module
            .proofs
            .theorem_citations
            .iter()
            .map(|row| row.machine)
            .collect();
        for machine in cited_machines {
            self.discard_contract_facts_for(machine);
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
                domain_sources: &self.elaboration.domain_sources,
            },
            &mut self.elaboration.tables,
            &self.elaboration.sources,
            &self.elaboration.requirements,
        )
    }
}

#[derive(Clone, Copy)]
struct Root {
    place: PlaceId,
    ty: StructuralTypeId,
    access: StructuralAccess,
    result: bool,
    has_entry: bool,
}

#[derive(Clone, PartialEq, Eq)]
enum Observation {
    Input(ValueId),
    Field(Version, usize, Vec<Segment>),
    Indexed(
        Version,
        usize,
        Vec<semantic_vocabulary::ScalarReadProjection>,
    ),
    Extent(Version, usize, Vec<Segment>),
    BytePredicate(
        Version,
        usize,
        Vec<Segment>,
        semantic_vocabulary::ByteSequencePredicate,
    ),
    Computed(ScalarTerm),
}

#[derive(Clone)]
struct Value {
    observation: Observation,
    ty: ScalarType,
}

#[derive(Clone, Default)]
struct Facts {
    values: Vec<Value>,
    premises: Vec<Proposition>,
    equations: Vec<Proposition>,
}

impl crate::known::ProofValues for Facts {
    fn count(&self) -> usize {
        self.values.len()
    }
    fn identity(&self, position: usize) -> Option<ValueId> {
        self.values.get(position)?;
        ValueId::new(position as u64 + 1)
    }
    fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        usize::try_from(value.get().checked_sub(1)?)
            .ok()
            .and_then(|index| self.values.get(index))
            .map(|value| value.ty)
    }
}

enum BindingError {
    Unsupported(&'static str),
    Unproved {
        error: Refusal,
        requirement: &'static str,
    },
}

impl From<&'static str> for BindingError {
    fn from(value: &'static str) -> Self {
        Self::Unsupported(value)
    }
}

struct Scope<'a, 'activity> {
    module: &'a TerminalModule,
    diagnostic: MachineId,
    inputs: Vec<ValueDeclaration>,
    result: Option<ValueDeclaration>,
    roots: Vec<Root>,
    subject_prefix: Vec<Segment>,
    completion: bool,
    facts: Facts,
    activity: &'activity mut crate::ProofSearchActivity,
}

impl<'a, 'activity> Scope<'a, 'activity> {
    fn for_signature(
        module: &'a TerminalModule,
        diagnostic: MachineId,
        inputs: Vec<ValueDeclaration>,
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        result: &terminal_psi::TerminalMachineResult,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        let mut roots = roots(structural_parameters);
        if let Some(result) = result.structural() {
            roots.push(Root {
                place: result.place,
                ty: result.structural_type,
                access: StructuralAccess::Owned,
                result: true,
                has_entry: false,
            });
        }
        Self {
            module,
            diagnostic,
            inputs,
            result: result.scalar(),
            roots,
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity,
        }
    }

    fn data_subject(
        module: &'a TerminalModule,
        diagnostic: MachineId,
        subject: PlaceId,
        carrier: StructuralTypeId,
        activity: &'activity mut crate::ProofSearchActivity,
    ) -> Self {
        Self {
            module,
            diagnostic,
            inputs: Vec::new(),
            result: None,
            roots: vec![Root {
                place: subject,
                ty: carrier,
                access: StructuralAccess::Owned,
                result: false,
                has_entry: false,
            }],
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity,
        }
    }
}

impl Scope<'_, '_> {
    fn subject_path<'path>(&self, path: &'path [Segment]) -> Cow<'path, [Segment]> {
        if self.subject_prefix.is_empty() {
            Cow::Borrowed(path)
        } else {
            Cow::Owned([self.subject_prefix.as_slice(), path].concat())
        }
    }

    fn descriptor_extent(
        &mut self,
        index: usize,
        root: Root,
        path: Vec<Segment>,
        ty: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, BindingError> {
        let selected = terminal_semantics::canonical_structural_path_tip(
            self.module.types.structural_types.iter(),
            root.ty,
            &path,
        )
        .ok_or("contract extent has no exact declared descriptor")?;
        // A borrowed byte view is a descriptor with a count, exactly as an
        // element view is (byte_views.md, "Collection view establishment"):
        // `out.length` of a `@mutable [u8]` formal is that count.
        if !matches!(
            selected.shape,
            terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
        ) {
            return Err("contract extent is not a borrowed view".into());
        }
        // A shared loan keeps its descriptor count through completion.
        // A replaceable descriptor needs a fact about its current count
        // before a completion clause can use it as an index bound.
        let stable = root.access == StructuralAccess::SharedBorrow
            || (root.access == StructuralAccess::Owned && !path.contains(&Segment::Referent));
        let version = if root.has_entry && (!self.completion || stable) {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(
            Observation::Extent(version, index, path),
            ScalarType::Integer(ty),
        )
    }

    fn observe(
        &mut self,
        observation: Observation,
        ty: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        if let Some(index) = self
            .facts
            .values
            .iter()
            .position(|value| value.observation == observation)
        {
            if self.facts.values[index].ty != ty {
                return Err("contract observation has inconsistent scalar types".into());
            }
            return Ok(ScalarTerm::value(
                ValueId::new(index as u64 + 1).expect("nonzero"),
                ty,
            ));
        }
        let id = ValueId::new(self.facts.values.len() as u64 + 1)
            .ok_or("contract logical value identity overflow")?;
        let subject = ScalarTerm::value(id, ty);
        if let Observation::Indexed(_, root_index, path) = &observation {
            if let Some(bound) = terminal_semantics::structural_observation_bound(path, &subject) {
                self.facts.equations.push(bound);
            }
            if let Some(root) = self.roots.get(*root_index)
                && let Some(upper) = terminal_semantics::structural_observation_upper_bound(
                    &self.module.types.structural_types,
                    root.ty,
                    path,
                    &subject,
                )
            {
                self.facts.equations.push(upper);
            }
        }
        self.facts.values.push(Value { observation, ty });
        Ok(subject)
    }

    fn prove(&mut self, goal: &Proposition) -> Result<(), BindingError> {
        self.prove_requirement(
            goal,
            "contract arithmetic is not proved total before its condition",
        )
    }

    fn prove_requirement(
        &mut self,
        goal: &Proposition,
        requirement: &'static str,
    ) -> Result<(), BindingError> {
        let unproved = |error| BindingError::Unproved { error, requirement };
        let context =
            PropositionContext::from_value_types(self.facts.values.iter().enumerate().map(
                |(index, value)| (ValueId::new(index as u64 + 1).expect("nonzero"), value.ty),
            ))
            .map_err(|_| {
                BindingError::Unsupported("contract logical inputs have unsupported scalar types")
            })?;
        let probe = ObligationId::new(1).expect("nonzero");
        let certificate = crate::search_certificate(
            &context,
            &self.facts,
            self.diagnostic,
            probe,
            goal,
            &self.facts.premises,
            &self.facts.equations,
            &[],
            self.activity,
            None,
            true,
        )
        .map_err(unproved)?;
        crate::verify_certificate(
            &context,
            self.diagnostic,
            probe,
            goal,
            &self.facts.premises,
            &self.facts.equations,
            &certificate,
        )
        .map_err(unproved)?;
        Ok(())
    }

    fn root(&self, place: PlaceId) -> Result<(usize, Root), BindingError> {
        let mut roots = self
            .roots
            .iter()
            .copied()
            .enumerate()
            .filter(|(_, root)| root.place == place);
        let (index, root) = roots.next().ok_or("contract field has no declared root")?;
        if roots.next().is_some() || (root.result && !self.completion) {
            return Err("contract field has an ambiguous or unavailable root".into());
        }
        Ok((index, root))
    }

    fn error(&self, error: BindingError, owner: &str) -> Refusal {
        match error {
            BindingError::Unsupported(detail) => crate::refusal(
                RefusalReason::Unsupported,
                self.diagnostic,
                Construct::Machine,
                &format!("{owner}: contract term formation: {detail}"),
            ),
            BindingError::Unproved { error, requirement } => {
                let reason = match error.reason {
                    RefusalReason::Unproved(
                        terminal_check_tables::UnprovedCause::NoRuleForGoalForm,
                    ) => RefusalReason::Unsupported,
                    _ => RefusalReason::Violation,
                };
                crate::refusal(
                    reason,
                    self.diagnostic,
                    Construct::Machine,
                    &format!("{owner}: {requirement}: {}", error.detail),
                )
            }
        }
    }

    /// A clause joins the premises only after all its terms form. Retrying
    /// pending clauses permits independent bounds in either authored order;
    /// a mutually pending cycle supplies no facts and cannot make progress.
    fn clauses<'clause>(
        &mut self,
        clauses: impl IntoIterator<Item = &'clause Proposition>,
        owner: &str,
    ) -> Checked<()> {
        let mut pending = Vec::new();
        for clause in clauses {
            conjuncts(clause, &mut pending);
        }
        while !pending.is_empty() {
            let mut rest = Vec::new();
            let mut failure = None;
            let previous = pending.len();
            for clause in pending {
                let checkpoint = self.facts.clone();
                match substitute_clause(clause, self) {
                    Ok(formed) => self.facts.premises.push(formed),
                    Err(error) => {
                        self.facts = checkpoint;
                        // Other total clauses this scalar binding does not
                        // serve supply no premise here. Arithmetic and byte
                        // observations must bind completely in this phase;
                        // byte carrier/path errors cannot be skipped.
                        if owes([clause]) {
                            failure = Some(self.error(error, owner));
                            rest.push(clause);
                        }
                    }
                }
            }
            if rest.len() == previous {
                return Err(failure.expect("pending clause has a refusal"));
            }
            pending = rest;
        }
        Ok(())
    }

    fn remap_integer_type(
        &mut self,
        integer: semantic_vocabulary::IntegerType,
    ) -> Result<semantic_vocabulary::IntegerType, BindingError> {
        let Some(semantic_vocabulary::IntegerWidth::Parameter(mut parameter)) = integer.width()
        else {
            return Ok(integer);
        };
        let width_ty = ScalarType::Integer(semantic_vocabulary::IntegerType::width_binder());
        let ScalarTerm::Value { id, .. } = self.value(parameter.value, width_ty)? else {
            return Err("contract width parameter is not a scalar input".into());
        };
        parameter.value = id;
        Ok(semantic_vocabulary::IntegerType::parameterized(
            integer.sign(),
            parameter,
        ))
    }

    fn remap_scalar_type(&mut self, ty: ScalarType) -> Result<ScalarType, BindingError> {
        match ty {
            ScalarType::Integer(integer) => {
                Ok(ScalarType::Integer(self.remap_integer_type(integer)?))
            }
            other => Ok(other),
        }
    }
}

fn conjuncts<'a>(clause: &'a Proposition, out: &mut Vec<&'a Proposition>) {
    let mut pending = vec![clause];
    while let Some(clause) = pending.pop() {
        if let Proposition::Conjunction(parts) = clause {
            pending.extend(parts.iter().rev());
        } else {
            out.push(clause);
        }
    }
}

impl ClauseBindings for Scope<'_, '_> {
    type Error = BindingError;
    fn requires_complete_terms(&self) -> bool {
        true
    }
    fn validate_float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), Self::Error> {
        // Formation checks a symbolic declaration equation. It mints no
        // concrete projection or runtime owner. Actual call imports perform
        // source correspondence after their ordinary argument substitution.
        Ok(())
    }
    fn value(&mut self, id: ValueId, ty: ScalarType) -> Result<ScalarTerm, BindingError> {
        let mut candidates = self
            .inputs
            .iter()
            .copied()
            .chain(self.result.filter(|_| self.completion))
            .filter(|value| value.id == id);
        let value = candidates
            .next()
            .ok_or("contract value has no declared input or available result")?;
        if candidates.next().is_some() || value.scalar_type != ty {
            return Err("contract value has ambiguous or inconsistent declaration".into());
        }
        let ty = self.remap_scalar_type(ty)?;
        self.observe(Observation::Input(id), ty)
    }

    fn field(
        &mut self,
        version: Version,
        place: PlaceId,
        path: &[Segment],
        ty: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        let (index, root) = self.root(place)?;
        let path = self.subject_path(path);
        if version == Version::Entry && !root.has_entry {
            return Err("contract result or data subject has no entry observation".into());
        }
        // A nominal view element does not prove that the element exists.
        // Fixed arrays carry their extent; open views need a separate bound.
        for (depth, segment) in path.iter().enumerate() {
            if matches!(segment, Segment::FixedIndex(_)) {
                let prefix = terminal_semantics::canonical_structural_path_tip(
                    self.module.types.structural_types.iter(),
                    root.ty,
                    &path[..depth],
                )
                .ok_or("contract index lost its exact declared collection")?;
                if !matches!(
                    prefix.shape,
                    terminal_psi::StructuralTypeShape::FixedArray { .. }
                ) {
                    return Err(
                        "contract view index needs an established extent observation".into(),
                    );
                }
            }
        }
        let found = terminal_semantics::canonical_primitive_read_type(
            self.module.types.structural_types.iter(),
            root.ty,
            &path,
        )
        .ok_or("contract field is not an admitted scalar projection")?;
        if found != ty {
            return Err("contract field scalar type differs from its declaration".into());
        }
        let live = root.access != StructuralAccess::Owned || path.contains(&Segment::Referent);
        let version = if root.has_entry && (!self.completion || !live || version == Version::Entry)
        {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(Observation::Field(version, index, path.into_owned()), ty)
    }

    fn structural_read(
        &mut self,
        place: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarReadProjection};
        use terminal_psi::ArrayExtent;
        let (root_index, root) = self.root(place)?;
        let path = self
            .subject_prefix
            .iter()
            .copied()
            .map(ScalarReadProjection::from)
            .chain(path.iter().cloned())
            .collect::<Vec<_>>();
        if path.last() == Some(&ScalarReadProjection::Alignment) {
            if root.access == StructuralAccess::WriteOnlyBorrow {
                return Err("location alignment requires a readable storage root".into());
            }
            if path
                .iter()
                .any(|step| matches!(step, ScalarReadProjection::Static(Segment::Case(_))))
            {
                // This scope does not bind an active case. The payload has
                // storage only while its own case is selected.
                return Err("location alignment of a payload needs its active case".into());
            }
        }
        let mut indices = Vec::new();
        let actual = terminal_semantics::structural_read_type_with_extents(
            self.module.types.structural_types.iter(),
            root.ty,
            &path,
            |position, extent| indices.push((position, extent)),
        )
        .ok_or("contract observation has no readable scalar at its indexed path")?;
        if actual != ty {
            return Err("indexed contract scalar differs from its declaration".into());
        }
        let count = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a carrier");
        for (position, extent) in indices {
            let index = match &path[position] {
                ScalarReadProjection::Index(term) => term.as_ref().clone(),
                ScalarReadProjection::Static(Segment::FixedIndex(index)) => ScalarTerm::Integer {
                    scalar_type: count,
                    value: IntegerValue::Unsigned(u128::from(*index)),
                },
                _ => return Err("contract collection selector is absent".into()),
            };
            let length = match extent {
                Some(ArrayExtent::Literal(length)) => ScalarTerm::Integer {
                    scalar_type: count,
                    value: IntegerValue::Unsigned(u128::from(length)),
                },
                Some(ArrayExtent::Parameter { owner, value }) if owner == self.diagnostic => {
                    let ty = self
                        .inputs
                        .iter()
                        .find(|row| row.id == value)
                        .ok_or("indexed contract extent has no declared input")?
                        .scalar_type;
                    self.value(value, ty)?
                }
                Some(ArrayExtent::Application(id)) => {
                    let scalar_type = self
                        .module
                        .scalars
                        .scalar_applications
                        .declaration(id)
                        .and_then(|application| application.scalar_type())
                        .ok_or("indexed contract extent has no declared application")?;
                    ScalarTerm::Application {
                        application: id,
                        scalar_type,
                    }
                }
                Some(ArrayExtent::Parameter { .. }) => {
                    return Err("indexed contract extent belongs to a different declaration".into());
                }
                None => {
                    // Its current count, observed on the same descriptor, bounds a view.
                    let descriptor = path[..position]
                        .iter()
                        .map(|part| match part {
                            ScalarReadProjection::Static(segment) => Some(*segment),
                            ScalarReadProjection::Referent => Some(Segment::Referent),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or("indexed descriptor needs its own extent observation")?;
                    self.descriptor_extent(root_index, root, descriptor, count)?
                }
            };
            self.prove_requirement(
                &terminal_semantics::scalar_index_bound(index, length)
                    .ok_or("contract index has no integer count bound")?,
                "contract index is not proved within its collection extent",
            )?;
        }
        let live = root.access != StructuralAccess::Owned
            || path.contains(&ScalarReadProjection::Referent);
        let version = if root.has_entry && (!self.completion || !live) {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(Observation::Indexed(version, root_index, path), ty)
    }

    fn extent(
        &mut self,
        place: PlaceId,
        path: &[Segment],
        ty: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, BindingError> {
        let (index, root) = self.root(place)?;
        let path = self.subject_path(path).into_owned();
        self.descriptor_extent(index, root, path, ty)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        place: PlaceId,
        path: &[Segment],
    ) -> Result<ScalarTerm, BindingError> {
        let (index, root) = self.root(place)?;
        let path = self.subject_path(path);
        // A declaration shape does not establish a selected case or a view's
        // runtime index. Those partial paths need their own observations.
        for (depth, segment) in path.iter().enumerate() {
            match segment {
                Segment::Case(_) => {
                    return Err("contract byte predicate needs an exact selected case".into());
                }
                Segment::FixedIndex(index) => {
                    let prefix = terminal_semantics::canonical_structural_path_tip(
                        self.module.types.structural_types.iter(),
                        root.ty,
                        &path[..depth],
                    )
                    .ok_or("contract byte predicate index has no exact declared collection")?;
                    if !matches!(prefix.shape,
                        terminal_psi::StructuralTypeShape::FixedArray { ref length, .. }
                            if length.literal().is_some_and(|length| *index < length))
                    {
                        return Err(
                            "contract byte predicate index needs a closed in-bounds array".into(),
                        );
                    }
                }
                Segment::Field(_) | Segment::Referent => {}
            }
        }
        // Inline byte fields carry their descriptor on the actual field row;
        // they need not have a separately materialized structural type row.
        let inline = match path.split_last() {
            Some((Segment::Field(field), prefix)) => {
                terminal_semantics::observed_field_declaration(
                    self.module.types.structural_types.iter(),
                    root.ty,
                    prefix,
                    *field,
                )
                .is_some_and(|field| field.field_type.byte_sequence_carrier().is_some())
            }
            _ => false,
        };
        let declared = terminal_semantics::canonical_structural_path_tip(
            self.module.types.structural_types.iter(),
            root.ty,
            &path,
        )
        .is_some_and(|selected| {
            terminal_semantics::byte_predicate_carrier(
                self.module.types.structural_types.iter(),
                selected.id,
            )
        });
        if !inline && !declared {
            return Err(
                "contract byte predicate has no exact byte descriptor or u8 array carrier".into(),
            );
        }
        // These are private logical observations, never a runtime read or a
        // grant of access. Actual storage availability remains independently
        // checked. Completion cannot reuse an entry predicate of live backing.
        let live = root.access != StructuralAccess::Owned || path.contains(&Segment::Referent);
        let version = if root.has_entry && (!self.completion || !live) {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(
            Observation::BytePredicate(version, index, path.into_owned(), predicate),
            ScalarType::Boolean,
        )
    }

    fn case(
        &mut self,
        _: PlaceId,
        _: &[Segment],
        _: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, BindingError> {
        Err("partial contract under a case requires its exact case observation".into())
    }

    fn computed(&mut self, mut term: ScalarTerm) -> Result<ScalarTerm, BindingError> {
        if let ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            ..
        } = &mut term
        {
            *source_type = self.remap_integer_type(*source_type)?;
            *target_type = self.remap_integer_type(*target_type)?;
        }
        // The result's carrier range is unavailable while proving formation.
        // Only the already formed operands can justify the new computation.
        term.visit_terms(|subject: &ScalarTerm| {
            if let Some(bound) = terminal_semantics::layout_observation_bound(
                &self.module.scalars.scalar_applications,
                subject,
            ) && !self.facts.equations.contains(&bound)
            {
                self.facts.equations.push(bound);
            }
        });
        if let Some(goal) = CanonicalScalarGoal::for_term(&term).map_err(|_| {
            BindingError::Unsupported("contract computation has inconsistent scalar semantics")
        })? {
            let goal = goal.kernel_proposition().map_err(|_| {
                BindingError::Unsupported("contract arithmetic has no canonical scalar goal")
            })?;
            self.prove(&goal)?;
        }
        let value = self.observe(Observation::Computed(term.clone()), term.scalar_type())?;
        let equation = Proposition::Equal(value.clone(), term);
        if !self.facts.equations.contains(&equation) {
            self.facts.equations.push(equation);
        }
        Ok(value)
    }
}

fn owes(clauses: impl IntoIterator<Item = impl std::borrow::Borrow<Proposition>>) -> bool {
    let mut owes = false;
    for clause in clauses {
        clause.borrow().visit_scalar_terms(|term| {
            // A total byte observation still owes its exact carrier and path.
            // Every declaration entrance must form it, even under Falsehood.
            owes |= matches!(
                term,
                ScalarTerm::ByteSequencePredicate { .. } | ScalarTerm::StructuralRead { .. }
            ) || !matches!(CanonicalScalarGoal::for_term(term), Ok(None));
        });
    }
    owes
}

fn roots(parameters: &[terminal_psi::StructuralParameterDeclaration]) -> Vec<Root> {
    parameters
        .iter()
        .map(|formal| Root {
            place: formal.place,
            ty: formal.structural_type,
            access: formal.access,
            result: false,
            has_entry: true,
        })
        .collect()
}

fn crash_clauses(routes: &[terminal_psi::CrashRouteBucket]) -> impl Iterator<Item = &Proposition> {
    routes
        .iter()
        .flat_map(|route| &route.alternatives)
        .filter_map(|guard| match guard {
            terminal_psi::CrashRouteGuard::Truth => None,
            terminal_psi::CrashRouteGuard::Predicate(predicate) => Some(predicate.proposition()),
        })
}

pub(crate) fn contract(
    module: &TerminalModule,
    diagnostic: MachineId,
    contract: &MachineContract,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    content_guarantees::contract(module, contract).map_err(|detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    })?;
    let guards: Vec<_> = crash_clauses(&contract.crash_routes)
        .chain(
            contract
                .declared_crash_routes
                .iter()
                .flat_map(|routes| crash_clauses(routes)),
        )
        .collect();
    if !owes(
        contract
            .requires
            .iter()
            .chain(&contract.source_checked_requires)
            .chain(contract.ensures.iter().map(|clause| &clause.proposition))
            .chain(
                contract
                    .outcome_specific_ensures
                    .iter()
                    .map(|clause| &clause.proposition),
            )
            .chain(guards.iter().copied()),
    ) {
        return Ok(());
    }
    let mut scope = Scope::for_signature(
        module,
        diagnostic,
        contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
            .copied()
            .collect(),
        &contract.structural_parameters,
        &contract.result,
        activity,
    );
    scope.clauses(&contract.requires, "callable requires")?;
    // Source-checked contracts are independently retained interfaces, not an
    // additional premise that can establish the executable input contract.
    let entry = scope.facts.clone();
    scope.clauses(&contract.source_checked_requires, "source requires")?;
    scope.facts = entry.clone();
    for guard in guards {
        scope.clauses(std::slice::from_ref(guard), "crash guard")?;
        scope.facts = entry.clone();
    }
    scope.completion = true;
    scope.clauses(
        &contract
            .ensures
            .iter()
            .map(|clause| clause.proposition.clone())
            .collect::<Vec<_>>(),
        "normal ensures",
    )?;
    let normal = scope.facts.clone();
    for clause in &contract.outcome_specific_ensures {
        scope.clauses(std::slice::from_ref(&clause.proposition), "outcome ensures")?;
        scope.facts = normal.clone();
    }
    Ok(())
}

/// Reconstruct from each real declaration namespace, including interfaces
/// without bodies. No source witness, cached row or executable arrival stands
/// in for a declaration's complete term inventory.
pub(crate) fn module(
    module: &TerminalModule,
    predicate_sources: &[terminal_check_tables::program::PredicateSource],
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let diagnostic = module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("nonzero"));
    if module
        .scalars
        .scalar_predicate_definitions
        .windows(2)
        .any(|pair| pair[0].declaration >= pair[1].declaration)
    {
        return Err(crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            "mathematical predicate declarations are duplicated or unordered",
        ));
    }
    for definition in &module.scalars.scalar_predicate_definitions {
        let source = predicate_sources
            .binary_search_by_key(&definition.declaration, |source| source.declaration)
            .ok()
            .map(|position| &predicate_sources[position]);
        let diagnostic = source.map_or(diagnostic, |source| source.machine);
        let invalid = |detail: &str| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                diagnostic,
                Construct::Machine,
                detail,
            )
        };
        if module
            .identities
            .text(definition.declaration)
            .is_none_or(str::is_empty)
        {
            return Err(invalid(
                "mathematical predicate has no exact declaration identity",
            ));
        }
        if definition
            .parameters
            .iter()
            .any(|parameter| !parameter.qualifications.is_empty())
        {
            return Err(invalid(
                "qualified mathematical predicate input is not supported",
            ));
        }
        let context = PropositionContext::from_value_types(
            definition
                .parameters
                .iter()
                .map(|parameter| (parameter.id, parameter.scalar_type)),
        )
        .map_err(|error| invalid(&format!("mathematical predicate formal scope: {error:?}")))?;
        let Some(body) = definition.clause_body().map_err(invalid)? else {
            continue;
        };
        context
            .validate(body)
            .map_err(|error| invalid(&format!("mathematical predicate formal scope: {error:?}")))?;
        let mut scope = Scope {
            module,
            diagnostic,
            inputs: definition.parameters.clone(),
            result: None,
            roots: Vec::new(),
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity: &mut *activity,
        };
        // The body defines a proposition; it supplies no premise, including
        // when a conjunct states a bound another conjunct would need.
        substitute_clause(body, &mut scope).map_err(|error| {
            let owner = source.map_or_else(
                || "mathematical definition".to_owned(),
                |source| format!("named predicate `{}`", source.name),
            );
            scope
                .error(error, &owner)
                .with_source_span(source.and_then(|source| source.source_span))
        })?;
    }
    for machine in &module.machines {
        contract(module, machine.id, &machine.contract, activity)?;
    }
    for declared in &module.execution.declaration_contracts {
        contract(module, diagnostic, declared, activity)?;
    }
    for boundary in &module.interfaces.boundary_machines {
        content_guarantees::boundary(module, boundary).map_err(|detail| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                diagnostic,
                Construct::Machine,
                detail,
            )
        })?;
        let guards: Vec<_> = crash_clauses(&boundary.crash_routes).collect();
        if !owes(
            boundary
                .scalar_requires
                .iter()
                .chain(&boundary.scalar_ensures)
                .chain(guards.iter().copied()),
        ) {
            continue;
        }
        let mut scope = Scope {
            module,
            diagnostic,
            inputs: boundary.scalar_contract_parameters().ok_or_else(|| {
                crate::refusal(
                    RefusalReason::Unsupported,
                    diagnostic,
                    Construct::Machine,
                    "boundary contract formal identities overflow",
                )
            })?,
            result: boundary.scalar_contract_result(),
            roots: roots(&boundary.structural_parameters),
            subject_prefix: Vec::new(),
            completion: false,
            facts: Facts::default(),
            activity: &mut *activity,
        };
        if let Some((place, ty)) = boundary.structural_contract_result() {
            scope.roots.push(Root {
                place,
                ty,
                access: StructuralAccess::Owned,
                result: true,
                has_entry: false,
            });
        }
        scope.clauses(&boundary.scalar_requires, "boundary requires")?;
        let entry = scope.facts.clone();
        for guard in guards {
            scope.clauses(std::slice::from_ref(guard), "boundary crash guard")?;
            scope.facts = entry.clone();
        }
        scope.completion = true;
        scope.clauses(&boundary.scalar_ensures, "boundary ensures")?;
    }
    data_domains(module, diagnostic, activity)?;
    content_projections::form(module, diagnostic, activity)?;
    for domain in &module.types.scalar_qualifications.domains {
        if let Some(predicate) = &domain.predicate
            && owes([&predicate.proposition])
        {
            let mut scope = Scope {
                module,
                diagnostic,
                inputs: vec![ValueDeclaration {
                    id: predicate.subject,
                    scalar_type: domain.carrier,
                    qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
                }],
                result: None,
                roots: Vec::new(),
                subject_prefix: Vec::new(),
                completion: false,
                facts: Facts::default(),
                activity: &mut *activity,
            };
            scope.clauses(
                std::slice::from_ref(&predicate.proposition),
                "scalar domain",
            )?;
        }
    }
    Ok(())
}

struct DataSubject<'a> {
    carrier: &'a StructuralTypeDeclaration,
    subject: PlaceId,
    prefix: Vec<Segment>,
    clauses: &'a [Proposition],
}

/// Read the storage coordinates already served by scalar clause binding.
fn clause_storage(term: &ScalarTerm) -> Option<(Version, PlaceId, &[Segment])> {
    match term {
        ScalarTerm::IntegerField {
            version,
            root,
            path,
            ..
        }
        | ScalarTerm::BooleanField {
            version,
            root,
            path,
        } => Some((*version, *root, path)),
        ScalarTerm::ViewExtent { root, path, .. } => Some((Version::Current, *root, path)),
        _ => None,
    }
}

impl DataSubject<'_> {
    fn observed_inline_paths(&self) -> Vec<Vec<Segment>> {
        let mut paths = Vec::new();
        for clause in self
            .clauses
            .iter()
            .filter(|clause| self.prefix.is_empty() || self.inline_clause(clause))
        {
            clause.visit_scalar_terms(|term| {
                let Some((Version::Current, root, path)) = clause_storage(term) else {
                    return;
                };
                let owners = if matches!(term, ScalarTerm::ViewExtent { .. }) {
                    path
                } else {
                    path.split_last().map_or(&[][..], |(_, owners)| owners)
                };
                if root == self.subject && !owners.is_empty() {
                    paths.push(owners.to_vec());
                }
            });
        }
        paths.sort_unstable();
        paths.dedup();
        paths
    }

    fn inline_clause(&self, clause: &Proposition) -> bool {
        let mut inline = true;
        clause.visit_scalar_terms(|term| {
            // A nested descriptor's type grants no facts about its borrowed
            // contents. Form those in their own declaration scope instead of
            // importing them as inline default premises.
            if matches!(term, ScalarTerm::ByteSequencePredicate { .. }) {
                inline = false;
            }
            if let Some((version, place, path)) = clause_storage(term) {
                // A nested carrier does not establish the contents of
                // its borrowed backing or any case-local storage here.
                inline &= place == self.subject
                    && version == Version::Current
                    && !path
                        .iter()
                        .any(|step| matches!(step, Segment::Referent | Segment::Case(_)))
                    && !matches!(term, ScalarTerm::ViewExtent { .. });
            }
        });
        inline
    }
}

/// Discover only inline values observed by a clause. Their own requirements
/// are established at those projections, and may themselves observe another
/// nested value. Form deeper declarations first, before any enclosing clause
/// can contribute assumptions.
fn add_projected_defaults<'types>(
    scope: &mut Scope<'types, '_>,
    ordered: &OnceCell<Vec<&'types StructuralTypeDeclaration>>,
    mut pending: Vec<DataSubject<'types>>,
    default_subject: PlaceId,
) -> Checked<()> {
    let types = &scope.module.types.structural_types;
    let mut visited = BTreeSet::new();
    let mut defaults = Vec::new();
    while let Some(subject) = pending.pop() {
        // A finite inline value has no type repeated on one storage path.
        if subject.prefix.len() >= types.len() {
            return Err(scope.error(
                "contract projection has a cyclic inline carrier".into(),
                "data domain",
            ));
        }
        for path in subject.observed_inline_paths() {
            let declarations = ordered.get_or_init(|| {
                let mut rows = types.iter().collect::<Vec<_>>();
                rows.sort_unstable_by_key(|row| row.id);
                rows
            });
            let lookup = |id| {
                let start = declarations.partition_point(|row| row.id < id);
                let row = *declarations.get(start)?;
                (row.id == id && declarations.get(start + 1).is_none_or(|next| next.id != id))
                    .then_some(row)
            };
            let selected = terminal_semantics::visit_canonical_inline_carriers(
                declarations.iter().copied(),
                lookup,
                subject.carrier,
                &path,
                |depth, carrier| {
                    if carrier.requires.is_empty() {
                        return;
                    }
                    let prefix = [subject.prefix.as_slice(), &path[..depth]].concat();
                    if visited.insert(prefix.clone()) {
                        pending.push(DataSubject {
                            carrier,
                            subject: default_subject,
                            prefix,
                            clauses: &carrier.requires,
                        });
                    }
                },
            );
            if selected.is_none() {
                return Err(scope.error(
                    "contract projection has no exact inline carrier".into(),
                    "data domain",
                ));
            }
        }
        if !subject.prefix.is_empty() {
            defaults.push(subject);
        }
    }
    defaults.sort_unstable_by(|left, right| {
        right
            .prefix
            .len()
            .cmp(&left.prefix.len())
            .then_with(|| left.prefix.cmp(&right.prefix))
    });
    for mut default in defaults {
        scope.subject_prefix = std::mem::take(&mut default.prefix);
        let clauses = default
            .clauses
            .iter()
            .filter(|clause| default.inline_clause(clause));
        scope.clauses(clauses, "data domain")?;
    }
    scope.subject_prefix.clear();
    Ok(())
}

fn data_domains(
    module: &TerminalModule,
    diagnostic: MachineId,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let mut predicates = module
        .types
        .structural_domains
        .iter()
        .filter_map(|domain| {
            let predicate = domain.predicate.as_ref()?;
            owes([&predicate.proposition]).then_some((domain.carrier, domain.id, Some(predicate)))
        })
        .collect::<Vec<_>>();
    predicates.sort_unstable_by_key(|&(carrier, domain, _)| (carrier, domain));
    let carrier_error = |detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            diagnostic,
            Construct::Machine,
            detail,
        )
    };
    let mut remaining = predicates.len();
    let ordered = OnceCell::new();
    let default_subject = PlaceId::new(1).expect("one is a place");
    for declared in &module.types.structural_types {
        let first = predicates.partition_point(|row| row.0 < declared.id);
        let end = predicates.partition_point(|row| row.0 <= declared.id);
        let domains = &mut predicates[first..end];
        if domains.is_empty() && !owes(&declared.requires) {
            continue;
        }
        let mut scope =
            Scope::data_subject(module, diagnostic, default_subject, declared.id, activity);
        let subjects = std::iter::once((default_subject, declared.requires.as_slice()))
            .chain(domains.iter().filter_map(|(_, _, predicate)| {
                let predicate = predicate.as_ref()?;
                Some((
                    predicate.subject,
                    std::slice::from_ref(&predicate.proposition),
                ))
            }))
            .map(|(subject, clauses)| DataSubject {
                carrier: declared,
                subject,
                prefix: Vec::new(),
                clauses,
            })
            .collect();
        add_projected_defaults(&mut scope, &ordered, subjects, default_subject)?;
        scope.clauses(&declared.requires, "data domain")?;
        let carrier_facts = std::mem::take(&mut scope.facts);
        for (_, _, predicate) in domains {
            let predicate = predicate
                .take()
                .ok_or_else(|| carrier_error("record domain has an ambiguous carrier"))?;
            // Both clauses constrain the same occupied carrier. Rebind its
            // source subject while observations keep the same scope slot.
            scope.roots[0].place = predicate.subject;
            scope.facts = carrier_facts.clone();
            scope.clauses(std::slice::from_ref(&predicate.proposition), "data domain")?;
            remaining -= 1;
        }
    }
    if remaining != 0 {
        return Err(carrier_error("record domain has no declared carrier"));
    }
    Ok(())
}
