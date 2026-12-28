// Builds reusable per-machine structures, shared module descriptor analyses, and prepared checking contexts.

use super::machine::{fill_contract_facts, form_body_facts};
use super::{Discharged, refusal, terminal_machine};
use crate::ProofSearchActivity;
use crate::control_flow::{graph::Graph, joins, rankings};
use crate::obligations::{formation, minted};
use crate::proofs::{equality, prove, theorems};
use crate::storage::{owned_cleanup, places};
use arena::IdTable;
use semantic_vocabulary::{
    BlockId, MachineId, ObligationId, PropositionContext, ScalarType, ValueId,
};
use terminal_check_tables::{Checked, Construct, MachineTables, RefusalReason};
use terminal_psi::{TerminalMachine, TerminalModule};

/// What one module's machine checks share: the module's analyses (its
/// descriptor rows, type index and borrowed-storage summaries) and the
/// callee summaries of graphs the analyses do not share, so each callee is
/// analyzed once per module rather than once per checked caller. Each
/// summary table serves graphs built one way, and a summary from one does
/// not describe another's rows.
pub(crate) struct ModuleCheckContext<'r, 'm> {
    /// Built from the module every table here was built from. A check of
    /// any other module, even an equal copy, builds its own.
    pub(crate) analyses: &'r terminal_semantics::ModuleAnalyses<'m>,
    /// Root snapshots from this worker's reference-end computation.
    pub(super) reference_history:
        Option<&'r terminal_semantics::reference_ends::ReferenceHistory<'r>>,
    /// For each machine check's own borrowed-storage graph when the module's
    /// nominal calls or scoped requirement addresses make the analyses' rows
    /// the wrong ones (`places::reference_graph_with_generic_calls`).
    pub(super) borrowed_storage: &'r terminal_semantics::descriptor_results::ModuleSummaries<'m>,
    /// The module's cleanup machines and types by identity, or why they
    /// have none; `minted` refuses each machine with that reason.
    pub(super) cleanup_catalog: &'r Result<owned_cleanup::Catalog<'m>, &'static str>,

    /// Shared per-module table of `carried_writable_referents_indexed` results.
    pub(super) carried_referents: &'r places::CarriedReferentsTable,
    /// Per-module field-overlap table derived once from `target_layout_applications`.
    pub(super) field_overlaps:
        &'r Result<std::sync::Arc<terminal_psi::OverlappingFields>, &'static str>,
    /// Per-module structural-type `requires` clause reachability bitsets.
    pub(super) type_clauses: &'r std::sync::Arc<places::ModuleTypeClauses>,
}

impl<'r, 'm> ModuleCheckContext<'r, 'm> {
    fn built_from(&self, module: &TerminalModule) -> bool {
        std::ptr::eq(self.analyses.module(), module)
    }

    /// The module's analyses, when these checks were built from `module`.
    pub(crate) fn analyses(
        &self,
        module: &TerminalModule,
    ) -> Option<&'r terminal_semantics::ModuleAnalyses<'m>> {
        self.built_from(module).then_some(self.analyses)
    }

    /// The cleanup catalog, when these checks were built from `module`.
    pub(crate) fn cleanup_catalog(
        &self,
        module: &TerminalModule,
    ) -> Option<&'r Result<owned_cleanup::Catalog<'m>, &'static str>> {
        self.built_from(module).then_some(self.cleanup_catalog)
    }
}

pub(crate) struct BranchWarningInputs {
    pub(crate) context: PropositionContext,
    pub(crate) graph: Graph,
}

/// What deciding one machine's obligations needs: value types, dominance,
/// and the proposition context; filling the knowledge table on the way.
/// Inference publishes contracts and proof rows. The control-flow edges,
/// value declarations and structural places are fixed when lowering finishes.
pub(crate) struct MachineStructure {
    rankings: Checked<rankings::Plan>, // Fixed at lowering; admitted per check against live callee write effects.
    pub(crate) join_plan: joins::JoinPlan, // Fixed join candidates/edges plus caches cleared on contract changes.
    pub(crate) types: std::sync::Arc<IdTable<ValueId, ScalarType>>,
    pub(crate) branch_inputs: std::sync::Arc<BranchWarningInputs>, // Shared with deferred branch-warning reporting.
    storage_boundaries: Checked<std::sync::Arc<places::StorageBoundaries>>,
}

/// Storage and scalar facts can depend on the current contracts of other
/// machines. Reuse them only while the module has the same contracts.
pub(crate) struct MachineProofInputs {
    storage: std::sync::Arc<places::StoragePlan>, // Reusable storage plan built once per contract epoch.
    facts: terminal_check_tables::MachineKnowledge, // Body-only knowledge rows (share_body marked).
    propositions: terminal_check_tables::MachinePropositions, // Body-only interned propositions matching facts.
}

pub(crate) struct FormedMachine {
    pub(crate) structure: std::sync::Arc<MachineStructure>, // Immutable across contract inference waves.
    pub(crate) inputs: std::sync::OnceLock<MachineProofInputs>, // Populated on first real check; never populated for bodyless requirements.
}

// Inference borrows only machines it actually examines. Discharge takes
// these slots by value, forming the rest on their owning workers.
pub(crate) type MachineStructures = IdTable<MachineId, std::sync::OnceLock<Checked<FormedMachine>>>;

impl MachineStructure {
    pub(crate) fn new(
        lowered: &TerminalMachine,
        tables: &MachineTables,
        declarations: &[terminal_psi::StructuralTypeDeclaration],
    ) -> Checked<Self> {
        let id = lowered.id;
        let graph = Graph::new(id, lowered, tables)?;
        // A value of a type parameter has no type the kernel could hold it at,
        // so the context does not list it (`concrete`). The machine's own places
        // are listed so a goal may name one: a byte predicate of an input view
        // (`Storage::byte_source`) stays a term over that input's place.
        let context = PropositionContext::from_value_types_and_places(
            tables
                .values
                .iter()
                .filter_map(|(id, row)| row.rigid.is_none().then_some((id, row.scalar_type))),
            lowered
                .structural_places
                .iter()
                .map(|place| (place.id, place.kind)),
        )
        .map_err(|_| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "value types do not form a proposition context",
            )
        })?;
        // Only the checker sees the stand-in type of a rigid value.
        let types = context
            .machine_value_types(tables.values.len())
            .unwrap_or_else(|| std::sync::Arc::new(tables.values.map(|_, row| row.scalar_type)));
        Ok(Self {
            rankings: rankings::form(lowered, tables, &graph, declarations),
            join_plan: joins::JoinPlan::form(lowered, tables, &graph)?,
            storage_boundaries: places::StorageBoundaries::form(id, lowered, tables, &graph),
            types,
            branch_inputs: std::sync::Arc::new(BranchWarningInputs { context, graph }),
        })
    }
}

impl std::ops::Deref for Prepared<'_> {
    type Target = MachineStructure;

    fn deref(&self) -> &Self::Target {
        &self.structure
    }
}

// Checking reads the graph and context; test support also reads the rest.
#[cfg_attr(not(any(test, feature = "test-support")), allow(dead_code))]
pub(crate) struct Prepared<'r> {
    pub(crate) structure: std::sync::Arc<MachineStructure>,
    /// The machine's borrowed-storage closure; shared rows borrow the
    /// module's analyses.
    reference_graph: terminal_semantics::DescriptorRows<'r>,
    pub(crate) ranking_bindings: std::sync::Arc<rankings::Bindings>,
}

/// The checking continuation borrows the same descriptor and storage analysis
/// that admitted rankings and filled knowledge. It cannot outlive preparation.
pub(crate) struct PreparedMachine<'scope, 'analysis> {
    pub(crate) formed_body_facts: bool,
    pub(crate) join_plan: &'scope joins::JoinPlan,
    pub(crate) module: &'analysis TerminalModule,
    pub(crate) lowered: &'analysis TerminalMachine,
    pub(crate) id: MachineId,
    pub(crate) types: &'scope IdTable<ValueId, ScalarType>,
    pub(crate) graph: &'scope Graph,
    pub(crate) context: &'scope PropositionContext,
    pub(crate) ranking_bindings: &'scope rankings::Bindings,
    pub(crate) normal_guarantees: &'scope minted::NormalGuarantees,
    pub(crate) storage: &'scope places::Storage<'analysis>,
    pub(crate) references:
        &'scope mut terminal_semantics::descriptor_results::DescriptorAnalysis<'analysis>,
}

pub(crate) struct JoinDecisions<'a> {
    pub(super) verdicts: &'a mut [Option<Checked<Discharged>>],
    pub(super) release_proofs: bool,
}

impl PreparedMachine<'_, '_> {
    /// Decides every arrival of this machine's joins into `decided`
    /// (`joins::check`) and returns the weakened joins.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_joins(
        &mut self,
        tables: &mut MachineTables,
        decided: Option<JoinDecisions<'_>>,
        counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
        unreached: &[ValueId],
        law_instances: equality::LawScope<'_>,
        allow_nested_parallel: bool,
        verified_goals: Option<&super::goals::VerifiedGoalTable>,
        pass_one_joins: Option<&super::PassOneJoinWitness>,
        reused_pass_one_prepared: bool,
        capture_join_witness: bool,
        defer_batch: bool,
        activity: &mut ProofSearchActivity,
    ) -> Checked<(
        Vec<BlockId>,
        Option<crate::KnowledgeIndex>,
        Option<super::PassOneJoinWitness>,
        Option<joins::DeferredJoinBatch>,
    )> {
        joins::check(
            &joins::Machine {
                formed_body_facts: self.formed_body_facts,
                allow_nested_parallel,
                plan: self.join_plan,
                module: self.module,
                lowered: self.lowered,
                storage: self.storage,
                id: self.id,
                graph: self.graph,
                context: self.context,
                unreached,
                law_instances,
                verified_goals,
                pass_one_joins,
                reused_pass_one_prepared,
                capture_join_witness,
            },
            tables,
            decided.as_ref().is_some_and(|output| output.release_proofs),
            decided.map(|output| output.verdicts),
            counterexamples,
            defer_batch,
            activity,
            self.references,
        )
    }
}

impl Prepared<'_> {
    #[cfg_attr(not(any(test, feature = "test-support")), allow(dead_code))]
    pub(crate) fn references<'a>(
        &'a self,
        types: &'a [terminal_psi::StructuralTypeDeclaration],
    ) -> terminal_semantics::descriptor_results::DescriptorAnalysis<'a> {
        terminal_semantics::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
            types,
            self.reference_graph.view(),
        )
    }
}

/// Fills `tables.knowledge` from the lowered form and builds what deciding
/// needs. Knowledge already present is kept: it is this machine's own.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn prepare<'module>(
    formed: formation::FormedModule<'module>,
    id: MachineId,
    tables: &mut MachineTables,
) -> Checked<Prepared<'module>> {
    let module = formed.source();
    let inhabitation = prepare_inhabitation(module, id)?;
    with_prepared_machine(
        formed,
        None,
        None,
        None,
        false,
        id,
        tables,
        &inhabitation,
        minted::ClaimRows::Alone,
        |_, _| Ok(()),
    )
    .map(|(prepared, (), _)| prepared)
}

pub(crate) fn prepare_inhabitation(
    module: &TerminalModule,
    id: MachineId,
) -> Checked<terminal_semantics::inhabitation::Inhabitation> {
    terminal_semantics::inhabitation::Inhabitation::prepare(
        &terminal_semantics::inhabitation::TerminalContracts::new(&module.types.structural_types),
    )
    .map_err(|_| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            "structural type contracts do not form one inhabitation family",
        )
    })
}

/// Keep analysis within one invocation while a caller checks the prepared
/// machine. The returned values own no borrow of this local working state.
/// `rows` says where the row check takes the machine's claims from; only a
/// machine check of the settled module shares the module's replays.
pub(crate) type InferenceAnalyses<'a> = Result<
    terminal_semantics::ModuleAnalyses<'a>,
    terminal_semantics::descriptor_results::DescriptorGraphError,
>;

/// Pass 1 structural preparation outputs reused in Pass 2 when optimization
/// changed only pure scalar operations or branch polarity without altering
/// structural storage, non-scalar scalar operands, `ranked_scc`, or callee
/// summaries.
pub(crate) struct PassOnePreparedReuse {
    pub(crate) structure: std::sync::Arc<MachineStructure>,
    pub(crate) storage_plan: std::sync::Arc<places::StoragePlan>,
    pub(crate) storage_facts: terminal_check_tables::MachineKnowledge,
    pub(crate) storage_propositions: terminal_check_tables::MachinePropositions,
    /// Present when Pass 1 `loans_with_index_proof` succeeded with zero conflicts,
    /// zero index-oracle queries, and the recorded `(lent_obligations, borrow_ends)`.
    pub(crate) loans_clean: Option<(
        Box<[semantic_vocabulary::ObligationId]>,
        Option<std::sync::Arc<[(semantic_vocabulary::EdgeId, semantic_vocabulary::PlaceId)]>>,
    )>,
    /// True when Pass 1 storage checks had zero `proof_gated_boolean_view_goals`,
    /// zero `irrefutable_cases`, zero `windows`, zero `case_goals`, zero
    /// `byte_predicate_establishments`, zero `DataDomain` obligations, and all
    /// `storage.uses` succeeded.
    pub(crate) storage_clean: bool,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn with_prepared_machine<'r, 'module: 'r, Outcome>(
    formed: formation::FormedModule<'module>,
    owned_formed: Option<Checked<FormedMachine>>,
    pass_one_prepared: Option<PassOnePreparedReuse>,
    inference_analyses: Option<&'r InferenceAnalyses<'module>>,
    capture_prepared: bool,
    id: MachineId,
    tables: &mut MachineTables,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    rows: minted::ClaimRows<'_, 'r, '_>,
    check: impl FnOnce(PreparedMachine<'_, '_>, &mut MachineTables) -> Checked<Outcome>,
) -> Checked<(Prepared<'r>, Outcome, Option<PassOnePreparedReuse>)> {
    let summaries = rows.module_checks();
    let module = formed.source();
    let machines = &module.machines;
    let lowered = terminal_machine(machines, id, id)?;
    let fill = tables.knowledge.is_empty();
    let local_inputs = std::sync::OnceLock::new();
    let owned_inputs;
    let from_owned = owned_formed.is_some();
    let reused_structure = pass_one_prepared.as_ref().map(|p| p.structure.clone());
    let (structure, inputs) = if let Some(structure) = reused_structure {
        (structure, &local_inputs)
    } else {
        match owned_formed {
            Some(row) => {
                let machine = row?;
                owned_inputs = machine.inputs;
                (machine.structure, &owned_inputs)
            }
            None => match formed.structures {
                Some(rows) => {
                    let machine = terminal_check_tables::row(rows, id, id, Construct::Machine)?
                        .get_or_init(|| {
                            MachineStructure::new(lowered, tables, &module.types.structural_types)
                                .map(|structure| FormedMachine {
                                    structure: std::sync::Arc::new(structure),
                                    inputs: Default::default(),
                                })
                        })
                        .as_ref()
                        .map_err(Clone::clone)?;
                    (machine.structure.clone(), &machine.inputs)
                }
                None => (
                    std::sync::Arc::new(MachineStructure::new(
                        lowered,
                        tables,
                        &module.types.structural_types,
                    )?),
                    &local_inputs,
                ),
            },
        }
    };
    let MachineStructure {
        rankings,
        join_plan,
        types,
        branch_inputs,
        storage_boundaries,
    } = structure.as_ref();
    let graph = &branch_inputs.graph;
    let context = &branch_inputs.context;
    // Before anything is decided: the rows must be the ones the lowered form
    // owes, at its points, or deciding every row proves nothing (`minted`).
    // A consumer re-checking a saved proof decides rows too, so it checks
    // them the same way.
    let normal_guarantees =
        minted::follow_the_lowered_form(id, formed, lowered, tables, types, inhabitation, rows)?;
    theorems::validate(module, lowered, tables, graph)?;
    // Machine checks of the settled module read `summaries`'s analyses.
    // Inference passes share a wave-scoped `ModuleAnalyses` carrying unaffected
    // descriptor rows and callee summaries across contract edits.
    let shared = summaries.and_then(|summaries| {
        summaries
            .analyses(module)
            .map(|analyses| (analyses, summaries))
    });
    let reference_graph = match inference_analyses.and_then(|batch| batch.as_ref().ok()) {
        Some(analyses) => places::reference_graph_with_generic_calls(
            module,
            Some(analyses),
            id,
            formed.nominal_calls(),
            formed.schemas,
        )?,
        None => places::reference_graph_with_generic_calls(
            module,
            shared.map(|(analyses, _)| analyses),
            id,
            formed.nominal_calls(),
            formed.schemas,
        )?,
    };
    let mut captured_prepared: Option<PassOnePreparedReuse> = None;
    let (ranking_bindings, result) = {
        let independent;
        let kind = terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage;
        let (mut references, type_index, layout_properties) = match shared {
            Some((analyses, summaries)) => {
                let mut references = analyses
                    .analysis(kind, &reference_graph)
                    .with_reference_history(summaries.reference_history);
                if let terminal_semantics::DescriptorRows::Owned(_) = &reference_graph {
                    references.share_summaries(summaries.borrowed_storage, formed.nominal_calls());
                }
                (references, analyses.types(), analyses.layout_properties())
            }
            None => {
                let result = match inference_analyses {
                    Some(batch) => batch,
                    None => {
                        independent = formed.analyses();
                        &independent
                    }
                };
                let analyses = result.as_ref().map_err(|error| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Machine,
                        &error.in_module(module),
                    )
                })?;
                (
                    analyses.analysis(kind, &reference_graph),
                    analyses.types(),
                    analyses.layout_properties(),
                )
            }
        };
        let reused_storage_plan = pass_one_prepared.as_ref().map(|p| p.storage_plan.clone());
        let mut storage = match reused_storage_plan
            .as_ref()
            .or_else(|| inputs.get().map(|input| &input.storage))
        {
            Some(plan) => places::Storage::for_plan(
                id,
                lowered,
                module,
                formed.nominal_calls(),
                graph,
                type_index,
                plan.clone(),
            ),
            None => places::Storage::from_boundaries(
                id,
                lowered,
                module,
                formed.nominal_calls(),
                graph,
                tables,
                types,
                type_index,
                shared.map(|(_, summaries)| summaries.carried_referents),
                shared.map(|(_, summaries)| summaries.field_overlaps),
                shared.map(|(_, summaries)| summaries.type_clauses),
                shared.map(|(_, summaries)| summaries.cleanup_catalog),
                &mut references,
                storage_boundaries.clone()?,
            )?,
        };
        storage.formed = Some(formed);
        storage.layout_properties = Some(layout_properties);
        storage.carried_referents = shared.map(|(_, summaries)| summaries.carried_referents);
        // Form the body facts during the first real check. The descriptor
        // analysis and storage are already live here, including for a witness.
        // Requirements with no body never request these facts.
        if formed.structures.is_some() && inputs.get().is_none() && pass_one_prepared.is_none() {
            let prior_facts = std::mem::take(&mut tables.knowledge);
            let prior_propositions = std::mem::take(&mut tables.propositions);
            let formed_facts = form_body_facts(
                module,
                id,
                lowered,
                tables,
                types,
                (&storage, &mut references),
            );
            let mut facts = std::mem::replace(&mut tables.knowledge, prior_facts);
            let mut propositions = std::mem::replace(&mut tables.propositions, prior_propositions);
            formed_facts?;
            facts.share_body();
            propositions.share_body();
            let _ = inputs.set(MachineProofInputs {
                storage: storage.shared_plan(),
                facts,
                propositions,
            });
        }
        let ranking_bindings =
            rankings
                .as_ref()
                .map_err(Clone::clone)?
                .admit(&storage, &mut references, module)?;
        if fill {
            storage.owed_are_minted(tables)?;
            if let Some(reused) = pass_one_prepared {
                tables.knowledge.clone_from(&reused.storage_facts);
                tables.propositions.clone_from(&reused.storage_propositions);
                super::machine::form_scalar_op_facts(module, id, lowered, tables, types)?;
            } else if capture_prepared {
                super::machine::form_storage_facts(
                    id,
                    lowered,
                    tables,
                    (&storage, &mut references),
                )?;
                tables.knowledge.share_body();
                tables.propositions.share_body();
                captured_prepared = Some(PassOnePreparedReuse {
                    structure: structure.clone(),
                    storage_plan: storage.shared_plan(),
                    storage_facts: tables.knowledge.clone(),
                    storage_propositions: tables.propositions.clone(),
                    loans_clean: None,
                    storage_clean: false,
                });
                super::machine::form_scalar_op_facts(module, id, lowered, tables, types)?;
            } else if let Some(input) = inputs.get() {
                tables.knowledge.clone_from(&input.facts);
                tables.propositions.clone_from(&input.propositions);
            } else {
                form_body_facts(
                    module,
                    id,
                    lowered,
                    tables,
                    types,
                    (&storage, &mut references),
                )?;
            }
            fill_contract_facts(module, id, lowered, tables, (&storage, &mut references))?;
        }

        let result = check(
            PreparedMachine {
                formed_body_facts: fill
                    && inputs.get().is_some()
                    && (from_owned || formed.structures.is_some()),
                join_plan,
                module,
                lowered,
                id,
                types,
                graph,
                context,
                ranking_bindings: &ranking_bindings,
                normal_guarantees: &normal_guarantees,
                storage: &storage,
                references: &mut references,
            },
            tables,
        )?;
        (ranking_bindings, result)
    };
    Ok((
        Prepared {
            structure,
            reference_graph,
            ranking_bindings,
        },
        result,
        captured_prepared,
    ))
}
