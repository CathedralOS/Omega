//! Complete unsealed Terminal program and its retained source correspondence.
//! Source handles are opaque publication/diagnostic custody, never proof facts.

use crate::CheckTables;
use crate::names::MachineNames;
use arena::IdTable;
use semantic_vocabulary::{
    BlockId, DomainSemanticId, EdgeId, MachineId, ObligationId, OperationId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_psi::TerminalModule;

/// Where one lowered construct came from. A construct that lowering made with
/// no authored counterpart says so and why; it never borrows a neighbouring
/// construct's position (`wiki/drafts/designs/stage_trust.md`: "Pointing back
/// to source never guesses").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceOrigin {
    Authored(source_text::SourceSpan),
    Unpositioned(Unpositioned),
}

/// Why a lowered construct has no source position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unpositioned {
    /// The authored typed-tree node carries an empty span.
    SpanAbsent,
    /// The machine's entry block.
    MachineEntry,
    /// The block that evaluates the right operand of `&&` or `||`.
    ShortCircuitRight,
    /// The join block of `&&` or `||` and the jump into it.
    ShortCircuitJoin,
    /// The block a guarded arm falls through to when its guard is false.
    DispatchContinuation,
    /// The join block of a value-position `match` and the jumps into it.
    MatchJoin,
    /// The head block of one member of a call component lowered as a loop.
    LoopHead,
    /// The Unit completion after a unit machine's last statement.
    ImplicitReturn,
    /// The block a call continues in after the edge that retires the homes
    /// of the record arguments it consumed.
    ArgumentRetirement,
    /// A stored reference descriptor's last-use disposition.
    ReferenceLastUse,
    /// The one call a conformance witness makes of the implementation.
    ConformanceWitness,
}

impl SourceOrigin {
    pub fn span(self) -> Option<source_text::SourceSpan> {
        match self {
            Self::Authored(span) => Some(span),
            Self::Unpositioned(_) => None,
        }
    }

    pub fn of(span: source_text::SourceSpan) -> Self {
        if span.span.start < span.span.end {
            Self::Authored(span)
        } else {
            Self::Unpositioned(Unpositioned::SpanAbsent)
        }
    }

    pub fn authored_span(self) -> Option<source_text::SourceSpan> {
        match self {
            Self::Authored(span) => Some(span),
            Self::Unpositioned(_) => None,
        }
    }
}

/// The source construct whose predicate an arrival must establish.
/// The invariant carries the proposition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EstablishedCondition {
    /// Each incoming assembly edge must prove the destination block's authored precondition.
    AssemblyBlockEntry(String),
    /// Every remaining arrival must satisfy the last authored guard.
    DispatchCoverage,
    /// `value as +D` for a domain with predicates
    /// (`wiki/spec/language/domains.md`, "Domain-only casts": "Has
    /// predicates | Prove them for this value."). Holds the domain's stated
    /// requirement, such as "domain `u64::D` requires `self > 0`".
    DomainMembership(String),
    /// A float narrowing whose result must equal its operand exactly. Holds
    /// the stated condition, such as "the float value is exactly
    /// representable in f32".
    ExactRepresentation(String),
    /// The normalized measure must lie inside its declared interval.
    RankRange,
    /// A recursive IncreasingTo transfer must preserve the declared bound.
    FixedRankBound,
    /// A ranked non-tail recursive call must strictly decrease its measure.
    RankDecrease,
}

/// One machine's source correspondence: one row per lowered identity, indexed
/// by that identity and minted in lockstep with it.
#[derive(Debug, Clone, Default)]
pub struct MachineSources {
    pub blocks: IdTable<BlockId, SourceOrigin>,
    pub operations: IdTable<OperationId, SourceOrigin>,
    pub edges: IdTable<EdgeId, SourceOrigin>,
    pub obligations: IdTable<ObligationId, SourceOrigin>,
    /// The authored callee token for an emitted call or folded tail call.
    /// Operation and edge origins keep the entire call for other diagnostics.
    pub call_targets: Vec<(terminal_psi::CallSite, source_text::SourceSpan)>,
    /// The member of the call component each loop head stands for, in
    /// block order (`lower`, `component`). The lowered form does not say
    /// which machine's body a head begins; a diagnostic about an arrival
    /// names it as the callee.
    pub heads: Vec<(BlockId, MachineId)>,
    /// Each cast that must establish a predicate continues in this block.
    /// Lowering retains its stated requirement for diagnostics; the lowered
    /// form carries the actual invariant and owes it on every arrival.
    pub predicate_establishments: Vec<(BlockId, EstablishedCondition)>,
    /// The statements lowering left out because the call before them never
    /// returns, one row per such call (`lower`, `body`). The lowered form
    /// holds nothing of them, so the advisory warning about them is read
    /// from here (`Elaboration::unreachable_statements`).
    pub unreachable: Vec<Unreachable>,
    /// Each authored transition or value-`match` arm that only some
    /// arrivals take, one row per arm (`lower`, `statement` and
    /// `match_value`). Whether an arm can be arrived at is
    /// the checker's question; the lowered form does not say which blocks
    /// begin an authored arm, so the advisory warning about an arm no
    /// arrival can take is read from here.
    pub branches: Vec<Branch>,
    /// Each authored `_` arm of a dispatch over a sum whose every declared
    /// case an earlier arm names (`lower`, `select`). No arrival takes such
    /// an arm, so lowering leaves it out, and the advisory warning about it
    /// is read from here (`Elaboration::dead_wildcards`).
    pub dead_wildcards: Vec<SourceOrigin>,
}

/// One authored arm of a transition or a value `match`, and where control
/// decides to take it.
/// `wiki/spec/language/state_contracts.md`, "Unreachable branches": "issue an
/// unreachable-branch warning when an authored branch contradicts its
/// machine's entry contract or established source facts independent of
/// specialization. The diagnostic identifies the branch condition and the
/// conflicting premises". `block` is the arm's first block, which the edge
/// of `decided_in`'s conditional alone enters, so the facts known at its
/// entry are the facts before the branch with its condition added; `arm`
/// is the authored arm and `condition` the guard that decides it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Branch {
    pub block: BlockId,
    pub decided_in: BlockId,
    pub arm: SourceOrigin,
    pub condition: SourceOrigin,
}

/// Executable statements written after a call that never returns.
/// `wiki/spec/language/state_contracts.md`, "Statements after a call that
/// never returns": "the call has no normal successor. Executable statements
/// written after it on that path are unreachable, not inherently erroneous".
/// `statement` is the first of them and `call` the call before it: "Issue
/// one advisory warning at the first unreachable executable statement, with
/// a note locating the call that prevents continuation, not one per
/// following statement."
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unreachable {
    pub statement: SourceOrigin,
    pub call: SourceOrigin,
}

/// One requirement a chosen provider supplies and the machine of the module
/// that realizes it. `provider` and `requirement` are declarations of the
/// judged source, compared by identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SuppliedRequirement {
    pub provider: SymbolHandle,
    pub requirement: SymbolHandle,
    pub machine: MachineId,
}

/// The result of elaborating everything one compilation is responsible for:
/// its entries, what its Build selected, every declaration of its subject,
/// and every machine those call.
/// A source binder's declared bound remains independent of its runtime
/// carrier. The checker rejoins every symbolic row to this retained context.
#[derive(Debug, Clone)]
pub struct GenericStorageBinding {
    pub parameter: SymbolHandle,
    pub ordinal: u32,
    pub storage: StructuralTypeId,
    pub identity: String,
    pub multiplicity: terminal_psi::StructuralMultiplicity,
}

/// One exact domain application. The declaration owns the family and its
/// routes; the semantic coordinate distinguishes its carrier and indices.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DomainInstance {
    pub declaration: SymbolHandle,
    pub identity: semantic_vocabulary::SemanticDomainId,
}

impl DomainInstance {
    /// Coordinate order of source domain sets within this compilation.
    pub const fn coordinates(self) -> (u32, u32, u32) {
        (
            self.declaration.arena_index(),
            self.declaration.generation(),
            self.identity.0,
        )
    }
}

/// The source application assigned a semantic domain in this module. The label is
/// for diagnostics. A package review compares the exact application.
#[derive(Debug, Clone)]
pub struct DomainSource {
    pub application: DomainInstance,
    pub label: String,
}

/// Source declaration and body that must justify a conservative witness call.
#[derive(Debug, Clone)]
pub struct RootWitnessCallee {
    pub requirement: MachineId,
    pub body: MachineId,
    pub declaration: Option<terminal_psi::CheckedMachineDeclaration>,
}

#[derive(Debug, Clone)]
pub struct Elaboration {
    /// A proof-only conformance root for an installation-bound requirement.
    /// Known reach must fit now; abstract child rows are checked against the
    /// exact selected provider at installation. Never an executable export.
    pub installation_bound_refinement: Option<MachineId>,
    /// Unsealed: no proof fields and no evidence. Its only type declarations
    /// are the record types its machines name and the subject declares. In a
    /// compilation's module (`elaborate`) each machine also states the
    /// declaration identity of the typed-tree machine it lowers (`declare`).
    pub module: TerminalModule,
    /// One checking-table group per machine, in the module's identity order.
    pub tables: CheckTables,
    pub sources: IdTable<MachineId, MachineSources>,
    /// The boundary requirement each `BoundaryMachineId` of the module
    /// lowers, as `machines` holds the machine of each `MachineId`. Empty
    /// for raw bodies. Publication reads it to tell which boundary calls
    /// are operations of a toolchain Build protocol.
    pub boundaries: IdTable<semantic_vocabulary::BoundaryMachineId, SymbolHandle>,
    /// The boundary slot trait or top-level requirement owning each
    /// `BoundaryMachineId`. For a requirement inherited from an ordinary
    /// parent trait into a boundary trait, this names that boundary slot
    /// rather than the ordinary declaring trait.
    pub boundary_owners: IdTable<semantic_vocabulary::BoundaryMachineId, SymbolHandle>,
    /// What diagnostics call each machine's constructs, read from the typed
    /// trees (`names`). Empty for bodies lowered without typed trees
    /// (`lower_bodies`): a message then names identities only.
    pub names: IdTable<MachineId, MachineNames>,
    /// The authored application which each semantic domain lowers.
    pub domain_sources: IdTable<DomainSemanticId, DomainSource>,
    /// Source span of the `Calling<Policy>` relationship for each published
    /// calling-policy request declaration.
    pub calling_relationship_spans:
        Vec<(terminal_psi::TerminalIdentityIndex, source_text::SourceSpan)>,
    /// The typed-tree machine each `MachineId` elaborates. The first entry
    /// is 1.
    pub machines: IdTable<MachineId, SymbolHandle>,
    /// Private checked helpers in the complete verification subject whose
    /// input clause was omitted. Every inferred condition must
    /// become a requirement at every invocation before the module is judged.
    /// Written `requires true` is complete even though it leaves no clause.
    /// Entries, selected providers and abstract requirements never appear here.
    pub private_inputs: Vec<MachineId>,
    /// The private subject machines whose callers in this compilation may
    /// use what the body returns beyond its written `ensures`
    /// (`read::Program::local_result_bodies`; state_contracts.md, "Local
    /// call summaries"). The checker derives each summary and proves it on
    /// every normal return before any caller reads it. Empty outside
    /// `elaborate`.
    pub local_results: Vec<MachineId>,
    /// The machines that stand for a requirement instead of a body: the
    /// rigid machine parameters of a generic check form (`lower_generic`).
    /// Each has its formals, result and contract and no block. Empty for
    /// every concrete module; a module that names one is never sealed,
    /// encoded or run (generics.md: "Generic bodies use the abstract
    /// requirement envelope").
    pub requirements: Vec<MachineId>,
    /// Witness requirement and concrete Product machine. A modular call may
    /// forget the body's narrower write frame only when the same compilation
    /// discharges that body under the same declared input contract.
    pub root_witness_callees: Vec<RootWitnessCallee>,
    /// Authored ceilings of abstract interfaces; omission remains distinct
    /// from an explicit empty row. Concrete modules publish full envelopes.
    pub requirement_ceilings: IdTable<MachineId, crate::contracts::RequirementCeilings>,
    /// Every call through an implementation parameter that a static
    /// application closed, with the member it selects.
    pub selections: Vec<Selected>,
    /// Actual generic helper applications read in this check form. Their
    /// bodies receive ordinary component and contract checks here; independent
    /// forms also check each template universally. These are not bodyless
    /// requirements and grant no unchecked guarantees.
    pub applications: Vec<MachineId>,
    /// How many of each machine's scalar formals are value parameters
    /// (`const Units: u64`) left rigid by a generic check form: they are the
    /// machine's last scalar formals, in declaration order, and no caller
    /// passes them. Zero for every machine of a concrete module, and empty
    /// for bodies lowered without typed trees.
    pub value_parameters: IdTable<MachineId, usize>,
    /// The actual static source binders whose telescope this check form
    /// quantifies, including unused binders. They are not runtime formals.
    /// Closed instances have none; a nonempty roster cannot be published.
    pub generic_binders: Vec<SymbolHandle>,
    pub generic_storage: Vec<GenericStorageBinding>,
    /// Complete nominal applications under each open call’s actual const inputs.
    /// These checking rows cannot grant executable publication.
    pub nominal_types: Vec<(MachineId, StructuralTypeId)>,
    pub nominal_calls: Vec<terminal_psi::generic_calls::NominalCallType>,
    /// The literals a requirement's value parameters are bound to in the
    /// machine that stands for it, in declaration order: a requirement read
    /// at the static arguments of a call (`Step::apply::<7>(x)`), in a generic
    /// check form or as a conformance witness. Empty for every other
    /// machine, and for bodies lowered without typed trees.
    pub value_arguments: IdTable<MachineId, Vec<semantic_vocabulary::ScalarTerm>>,
    /// The subject's generic declarations, including data predicates. Each
    /// must be judged in its own form; none is a machine of this module. A body is
    /// checked once as written, with its parameters rigid, or once per
    /// alternative of a finite family it lists (`elaborate_generic_forms`).
    /// The machines stage 04 generated from them for the program's own
    /// applications are closed machines of this module. Empty outside
    /// `elaborate`.
    pub generic_templates: Vec<SymbolHandle>,
    /// The operation each implementation the subject declares selects for
    /// each requirement of its trait. Each is a declaration the compilation
    /// must judge, and none is a machine of this module: that the operation
    /// refines the requirement is a statement of its own
    /// (`elaborate_witness`). Empty outside `elaborate`.
    pub conformance_witnesses: Vec<ConformanceWitness>,
    /// The machine of this module each chosen provider gives each
    /// requirement of the slot it supplies (`Compilation::supplies`), in
    /// supply order. One module holds the providers chosen for every
    /// target, so two rows may name one requirement under different
    /// providers; a consumer follows a requirement into the machine of the
    /// provider it settled on, never into "the" provider of the requirement.
    /// Empty outside `elaborate`.
    pub supplied: Vec<SuppliedRequirement>,
    /// Source-declared candidate rows awaiting the complete compilation's
    /// body/refinement judgments. Final catalog formation moves these rows
    /// into the module only after those obligations have been discharged.
    pub provider_candidate_intents: Vec<terminal_psi::ProviderCandidateConformance>,
    /// Closed conformance witnesses for isolated boundary-requirement witness
    /// and generic check-form modules, exposed to domain-issuance checks during
    /// qualification replay without synthesizing nonexistent boundary rows.
    pub witness_boundary_conformances: Vec<terminal_psi::ClosedConformanceApplication>,
    /// The machines of a compilation's module that were given no declaration
    /// identity, each with the reason (`declare`). A module that lists one is
    /// judged like any other and is never published. Empty outside
    /// `elaborate`, whose forms are not programs.
    pub undeclared: Vec<(MachineId, &'static str)>,
    /// Complete operational questions for explicitly undeclared source check
    /// frames, ordered strictly by machine identity. These are checking inputs,
    /// never named runtime publication or executable declaration authority.
    pub check_form_envelopes: Vec<terminal_psi::TerminalMachineEnvelope>,
    /// Exact callback requirements and applications used to reconstruct each
    /// generic body's reach. Open terms remain checking inputs, never runtime
    /// callable envelopes or permission to publish an executable closure.
    pub static_reach_parameters: Vec<terminal_psi::static_reach::StaticReachParameter>,
    pub static_reach_applications: Vec<terminal_psi::static_reach::StaticReachApplication>,
    pub static_reach_summaries: Vec<terminal_psi::static_reach::StaticReachSummary>,
    pub generic_callable_declarations: Vec<crate::contracts::GenericCallableDeclaration>,
    /// Complete normalized questions formed before Terminal judgment. Their
    /// source coordinates are opaque association/diagnostic custody only.
    pub reach: crate::contracts::ServiceReach,
    pub external_provider_candidates: Vec<crate::contracts::ExternalProviderCandidate>,
    pub static_schemas: Vec<crate::contracts::StaticSchemaQuestion>,
    pub static_conformances: Vec<crate::contracts::StaticConformanceQuestion>,
    /// Diagnostic custody only. The module owns predicate bodies and formals;
    /// these rows cannot add a definition or affect its arithmetic judgment.
    pub predicate_sources: Vec<PredicateSource>,
    /// Source applications that unfold while reading a declaration. Their
    /// preconditions are formation questions even when the value is discarded.
    pub clause_applications: Vec<ClauseApplications>,
}

/// The formal observations shared by the applications in one authored signature.
#[derive(Debug, Clone)]
pub struct ClauseApplications {
    pub diagnostic: MachineId,
    pub inputs: Vec<terminal_psi::ValueDeclaration>,
    pub places: Vec<terminal_psi::StructuralParameterDeclaration>,
    pub result: terminal_psi::TerminalMachineResult,
    pub calls: Vec<ClauseCall>,
}

/// One selected call's substituted requirement, with only the conditions
/// available at that expression before the call forms its result.
#[derive(Debug, Clone)]
pub struct ClauseCall {
    pub premises: Vec<semantic_vocabulary::Proposition>,
    pub requirement: semantic_vocabulary::Proposition,
    pub at_completion: bool,
    pub source: Option<source_text::SourceSpan>,
}

/// The complete declared identity of the source implementation operand and
/// the exact declaration that supplied it. This is source-preparation metadata,
/// not a runtime conformance record or permission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedSourceOperand {
    pub identity: String,
    pub supplier: SymbolHandle,
    pub static_record: Option<SelectedStaticRecordOperand>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedStaticRecordOperand {
    pub parameter: SymbolHandle,
    pub application: String,
}

/// The source of a retained predicate, ordered by its module declaration identity.
#[derive(Debug, Clone)]
pub struct PredicateSource {
    pub declaration: terminal_psi::TerminalIdentityIndex,
    pub name: String,
    pub machine: MachineId,
    pub source_span: Option<source_text::SourceSpan>,
}

/// One call through an implementation parameter in a machine stage 04
/// generated for a static application: which machine holds the call, the
/// parameter and the requirement it was written against, and the member the
/// application selected for it. All identities; nothing here is a spelling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Selected {
    pub caller: MachineId,
    /// The exact public header used by this invocation. Synthetic checking
    /// models without a source call leave this absent.
    pub required_contract: Option<semantic_vocabulary::ContractId>,
    /// The complete operand and its actual supplying declaration before source
    /// closes. Synthetic checking models have no source operand.
    pub source_operand: Option<SelectedSourceOperand>,
    pub parameter: SymbolHandle,
    pub declaring_trait: SymbolHandle,
    pub requirement: SymbolHandle,
    pub implementation: MachineId,
    /// The literals the call binds the requirement's value parameters to
    /// (`Selected::apply::<7>(x)`), in declaration order, read from the
    /// call's own static arguments; empty when it has none.
    pub value_arguments: Vec<semantic_vocabulary::ScalarTerm>,
}

/// One row of an implementation: the machine it selects for a requirement of
/// its trait. conformances.md, "Binding a machine to a requirement": the
/// machine "refines the complete requirement: parameters, results,
/// preconditions, guarantees", and "A matching signature is insufficient."
/// So each row a subject declares is an obligation of its own, whether or
/// not the program selects the implementation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformanceWitness {
    pub declaring_trait: SymbolHandle,
    pub requirement: SymbolHandle,
    pub implementation: SymbolHandle,
    /// Exact applied values; empty for a universally checked declaration.
    pub value_arguments: Vec<semantic_vocabulary::ScalarTerm>,
}

/// Symbolic root of a data invariant, substituted before observing storage.
pub fn self_place() -> Option<semantic_vocabulary::PlaceId> {
    semantic_vocabulary::PlaceId::new(1)
}

impl Elaboration {
    /// Total lowered operations across all machines in this elaboration.
    pub fn lowered_instruction_count(&self) -> u64 {
        if !self.sources.is_empty() {
            self.sources
                .values()
                .map(|machine| machine.operations.len() as u64)
                .sum()
        } else {
            self.module.operation_count()
        }
    }

    /// Total checking obligations recorded across all machines in this elaboration.
    pub fn obligation_count(&self) -> u64 {
        self.tables
            .machines
            .values()
            .map(|machine| machine.obligations.len() as u64)
            .sum()
    }

    /// Every machine control can pass to from `roots` through the module's
    /// calls, the roots included, sorted. `None` when that set cannot be
    /// read from the calls, so the caller must take every machine.
    ///
    /// The calls followed are the ones the reach judgment charges a caller
    /// for (`ceilings`): each invocation row that names a machine, and each
    /// tail call of a call formation. A machine may also be arrived at with
    /// no call naming it: through a selector value or a dispatch table, as a
    /// callback, an installed interrupt
    /// or a task activation. A module that holds any of those gives no
    /// answer, and neither does a root or callee with no rows here.
    pub fn call_closure(
        &self,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Option<Vec<MachineId>> {
        use crate::edges::Callee;
        use semantic_vocabulary::TargetMachineCallable;
        let module = &self.module;
        if !module.interfaces.callback_applications.is_empty()
            || !module
                .interfaces
                .installed_interrupt_registrations
                .is_empty()
            || !module.execution.task_activation_demands.is_empty()
        {
            return None;
        }
        let mut reached: Vec<MachineId> = roots.into_iter().collect();
        reached.sort_unstable();
        reached.dedup();
        let mut pending = reached.clone();
        while let Some(caller) = pending.pop() {
            let machine = module.machine(caller)?;
            let mut callees = Vec::new();
            for call in self.tables.machines.get(caller)?.invocations.values() {
                match call.callee {
                    Callee::Declared(TargetMachineCallable::Machine(callee)) => {
                        callees.push(callee);
                    }
                    Callee::Declared(TargetMachineCallable::Boundary(_)) => {}
                    Callee::Selected { .. } => return None,
                }
            }
            callees.extend(
                machine
                    .call_formations
                    .iter()
                    .filter_map(|formation| formation.tail_callee),
            );
            for callee in callees {
                if let Err(position) = reached.binary_search(&callee) {
                    reached.insert(position, callee);
                    pending.push(callee);
                }
            }
        }
        Some(reached)
    }

    /// The unreachable statements this program's authored machines hold,
    /// each with its machine, in machine order.
    ///
    /// A machine whose declaration says it was generated to close a static
    /// application is left out: what is unreachable there may be so only
    /// for that application's arguments (state_contracts.md:
    /// "Unreachability arises only through generic specialization or
    /// compile-time selection: accepted; no warning solely for that
    /// specialization"). A generic machine whose statements are unreachable
    /// as written says so in its own check form, where its parameters are
    /// rigid and a requirement is called through its interface contract.
    pub fn unreachable_statements(&self) -> impl Iterator<Item = (MachineId, Unreachable)> + '_ {
        authored_machine_sources(&self.module, &self.sources).flat_map(|(machine, sources)| {
            sources.unreachable.iter().map(move |row| (machine, *row))
        })
    }

    /// The authored transition arms of this program's authored machines,
    /// each with its machine, in machine order. Generated machines are left
    /// out for the reason `unreachable_statements` gives: "Do not warn
    /// merely because ordinary generic specialization or compile-time
    /// selection removes an alternative; a generic branch that already
    /// contradicts its own contract is not exempt" (state_contracts.md,
    /// "Unreachable branches"), and the generic machine's own check form is
    /// where it is judged as written.
    pub fn authored_branches(&self) -> impl Iterator<Item = (MachineId, &[Branch])> + '_ {
        authored_machine_sources(&self.module, &self.sources)
            .filter(|(_, sources)| !sources.branches.is_empty())
            .map(|(machine, sources)| (machine, sources.branches.as_slice()))
    }

    /// The `_` arms of this program's authored machines that no declared
    /// case reaches, each with its machine, in machine order. Generated
    /// machines are left out for the reason `authored_branches` gives.
    pub fn dead_wildcards(&self) -> impl Iterator<Item = (MachineId, SourceOrigin)> + '_ {
        authored_machine_sources(&self.module, &self.sources).flat_map(|(machine, sources)| {
            sources
                .dead_wildcards
                .iter()
                .map(move |arm| (machine, *arm))
        })
    }
}

/// Borrows authored source groups without searching every declaration for every
/// source row. A specialization is excluded only when a declaration says it is
/// generated; source rows without such a declaration retain their diagnostics.
/// Separate field borrows let a checker mutate its tables while retaining these
/// immutable source slices.
pub fn authored_machine_sources<'sources>(
    module: &TerminalModule,
    sources: &'sources IdTable<MachineId, MachineSources>,
) -> impl Iterator<Item = (MachineId, &'sources MachineSources)> + 'sources {
    let mut generated = sources.map(|_, _| false);
    for declared in &module.machines {
        if declared
            .declaration
            .as_ref()
            .is_some_and(|declaration| declaration.specialization.is_some())
            && let Some(generated) = generated.get_mut(declared.id)
        {
            *generated = true;
        }
    }
    sources
        .iter()
        .filter(move |(machine, _)| generated.get(*machine) == Some(&false))
}
