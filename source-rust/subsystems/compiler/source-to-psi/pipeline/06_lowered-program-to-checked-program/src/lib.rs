#![forbid(unsafe_code)]

// Crate-wide aliases for sibling stages and the shared test fixtures.
#[cfg(test)]
use prepared_typed_trees_to_lowered_program as lowering;
#[cfg(test)]
use source_admission::LoadedSource;
#[cfg(test)]
use source_declarations::declaration_selection;
#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
#[cfg(test)]
use source_symbol_table::{source_inputs, source_symbols};
#[cfg(test)]
use symbol_resolved_trees_to_typed_trees as typing;
#[cfg(test)]
use syntax_trees_to_symbol_resolved_trees::resolution;
#[cfg(test)]
use typed_trees::source_state;
#[cfg(test)]
use typed_trees_to_prepared_typed_trees as preparation;
#[cfg(test)]
#[path = "../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

#[cfg(test)]
fn prepare_fixture(typed: source_state::TypedTrees) -> preparation::PreparedTypedTrees {
    preparation::prepare_typed_trees(typed, &[], &[]).expect("prepare checker fixture")
}

/*
Discharge on the lowered form: settle every obligation that elaboration
minted. The proof kernel accepts certificates for proof goals. A ground
layout call requirement retains its exact predicate for the selected target
closure; that target must establish it before admitting execution.
(`wiki/drafts/designs/check_on_lowered_form.md`, "Route one";
`wiki/drafts/designs/stage_trust.md`, rule 2.)

Per machine it does five things:

- Checks that the rows it is about to decide are the ones the lowered form
  owes, each at the point of what owes it (`minted`). The lowered form names
  every obligation itself, so a table with a row missing, restated over
  another subject or moved to another point is refused before any proof.
- Fills the `knowledge` table from the lowered form alone: each entry
  `requires` clause at the entry block, each operation's result equation on
  its normal successor (Terminal semantics states it), each field read's
  equation with the one value its place holds on every path to it (`places`,
  the same walk a copy's leaves are resolved by), each `requires` clause of
  a data type that a read of established storage can state on its value,
  and each callee `ensures` clause, under the call's actuals, after the call.
  The checker derives this knowledge from the lowered program it judges.
- Judges initialization: every operation and terminator that reads storage
  gets one verdict, `Unestablished` when some path to it supplies no
  established value for a scalar leaf it reads (`places`). It is a
  structural judgment over the write log and the graph, not an obligation,
  so it has no certificate.
- Follows each invariant window: a store or zero establishment that was not
  shown to keep a data type's clause opens one on its place, the one
  reaching walk finds every consumption point it reaches open, and the
  clause is proved again there by the same prover (`places`,
  `Storage::consumptions`). Zeroed storage of a gated type observed while
  its window is open is `Unestablished`.
- States each obligation's goal over Terminal values: an operation's safety
  goal is Terminal semantics' own canonical goal, a call requirement is the
  callee's `requires` clause under the call's actuals, a normal guarantee is
  this machine's `ensures` clause.
  A data type's `requires` clause is stated over the values its place holds
  once the owing operation completes (`places`, `Storage::domain_goal`).
  Every clause, whoever owns it, is stated over this machine's values by the
  one substitution (`substitute`).
- Passes the knowledge whose program point dominates the obligation's to one
  prover (`prove`), which emits a certificate, and asks the kernel to decide
  it.

A loop head's invariant, the `requires` of the machine lowered beneath it, is
proved on every arrival (`ArrivalInvariant`) and known from the head's entry
on (`arrivals`). Kinds outside those five are refused as `Unsupported`.
*/

// Read the stage from verdict; publication only receives accepted results.
mod publication;
mod verdict;

mod calls {
    pub(crate) mod call_contracts;
    pub(crate) mod callable_arrivals;
    pub(crate) mod entry_inputs;
    pub(crate) mod external_providers;
    pub(crate) mod nominal_calls;
    pub(crate) mod refinement;
    pub(crate) mod result_summaries;
    pub(crate) mod static_contracts;
}
mod effects {
    pub(crate) mod ceilings;
    pub(crate) mod crashes;
    pub(crate) mod operational;
    pub(crate) mod static_reach;
}
mod control_flow {
    pub(crate) mod arrivals;
    pub(crate) mod graph;
    pub(crate) mod joins;
    pub(crate) mod rankings;
}
mod proofs {
    pub(crate) mod equality;
    pub(crate) mod known;
    pub(crate) mod laws;
    pub(crate) mod membership_tests;
    pub(crate) mod prove;
    pub(crate) mod reuse;
    pub(crate) mod theorems;
}
mod storage {
    pub(crate) mod generic_storage;
    pub(crate) mod owned_cleanup;
    pub(crate) mod places;
}
mod obligations {
    pub(crate) mod formation;
    pub(crate) mod machine_batch;
    pub(crate) mod machine_inputs;
    pub(crate) mod minted;
}
mod reports {
    pub(crate) mod branch_warnings;
    pub(crate) mod describe;
}

use calls::{
    call_contracts, callable_arrivals, entry_inputs, external_providers, nominal_calls, refinement,
    result_summaries, static_contracts,
};
use control_flow::{arrivals, graph, joins, rankings};
use effects::{ceilings, crashes, operational, static_reach};
use obligations::{formation, machine_batch, machine_inputs, minted};
use proofs::{equality, known, laws, membership_tests, prove, reuse, theorems};
use reports::{branch_warnings, describe};
use storage::{generic_storage, owned_cleanup, places};

/// Default summand limit per attempted automatic compatibility-proof product
/// expansion (`wiki/spec/build/configuration.md#proof-work-policy`).
pub const DEFAULT_PROOF_INDEX_EXPANSION_TERMS: usize = equality::MAX_SUMMANDS;

/// Automatic discharge mode for proof checking
/// (`wiki/spec/proofs/contracts.md#required-automatic-discharge`,
/// `wiki/spec/build/command_line.md#checker-conformance`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum AutomaticDischargeMode {
    /// Run the required automatic floor first, then optional beyond-floor automation.
    #[default]
    Default,
    /// Restrict automatic discharge to the required automatic proof floor only.
    FloorOnly,
}

/// Proof-work policy admitted by the root Build for checking one Product
/// (`wiki/spec/build/configuration.md#proof-work-policy`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProofWorkPolicy {
    pub index_expansion_terms: usize,
    pub automatic_discharge: AutomaticDischargeMode,
}

impl ProofWorkPolicy {
    pub fn with_index_expansion_terms(limit: u64) -> Self {
        let limit = usize::try_from(limit).unwrap_or(usize::MAX).max(1);
        Self {
            index_expansion_terms: limit,
            automatic_discharge: AutomaticDischargeMode::Default,
        }
    }

    pub fn with_automatic_discharge(mut self, mode: AutomaticDischargeMode) -> Self {
        self.automatic_discharge = mode;
        self
    }

    pub const fn floor_only(self) -> bool {
        matches!(self.automatic_discharge, AutomaticDischargeMode::FloorOnly)
    }
}

impl Default for ProofWorkPolicy {
    fn default() -> Self {
        Self {
            index_expansion_terms: DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
            automatic_discharge: AutomaticDischargeMode::Default,
        }
    }
}

pub use publication::{
    AcceptedAdvisories, CheckedPublication, judge_publication, judge_publication_with_policy,
};
pub use verdict::judge_compilation_with_policy;

pub use formation::{ReplayScope, prepare_replay};
pub use places::{ConflictingLoan, LoanConflict};
pub use prove::ProofSearchActivity;
pub use rankings::FiniteIntegerRanking;
#[cfg(not(any(test, feature = "test-support")))]
pub use refinement::finalize_callable_refinements;
#[cfg(any(test, feature = "test-support"))]
pub use refinement::{finalize_callable_refinements, prove_callable_refinement};
#[cfg(not(any(test, feature = "test-support")))]
pub use reuse::{Carried, CarriedForm, Selection};
#[cfg(any(test, feature = "test-support"))]
pub use reuse::{
    Carried, CarriedForm, Selection, reverify, reverify_at_call, reverify_specialization,
};
pub use terminal_check_tables::compilation::{CallableFormationDefect, CallableFormationFailure};
#[cfg(any(test, feature = "test-support"))]
pub use verdict::{
    AcceptedClosure, CompilationRefusal, ConflictingUse, ConsumptionSite, ExceededReach,
    ObligationSource, PublicationError, RoutePublication, RouteVerdict, RuleViolation,
    UnestablishedUse, UnprovedObligation, judge, judge_compilation,
};
#[cfg(not(any(test, feature = "test-support")))]
pub use verdict::{
    AcceptedClosure, CompilationRefusal, ObligationSource, RouteVerdict, UnprovedObligation,
};

#[cfg(test)]
pub(crate) use prove::has_rules_for;

#[cfg(test)]
mod tests;

use arena::IdTable;
use proof_admission::{
    AcceptedFact, CertificateEnvelope, EvidenceRoute, Obligation, ObligationClass,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity, ClauseOperand,
    ClauseValue, EdgeId, EvidenceIdentity, IntegerMathTerm, InvocationSite, MachineId,
    ObligationId, OperationId, PlaceId, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralCaseId, ValueId,
};
use terminal_check_tables::edges::{Actual, Callee, Destination};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::{Justification, KnowledgeRow};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{TerminalMachine, TerminalModule, Terminator};

use graph::Graph;

/// What the affine check (`verdict::check_affine`) established about each
/// machine of the settled module the machine check then reads.
pub(crate) struct VerifiedAffine {
    /// The borrowed names each machine's verified ownership walk ends, by
    /// edge; only machines that end some, sorted by machine.
    pub(crate) borrow_ends: Vec<(MachineId, Vec<(EdgeId, PlaceId)>)>,
    /// Each machine's claim-receiver result (`minted::ReceivedClaims`),
    /// sorted by machine.
    pub(crate) claims: Vec<(MachineId, minted::ReceivedClaims)>,
}

/// What the kernel accepted for one obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    /// The goal the kernel decided, over this machine's values.
    pub goal: Proposition,
    /// The knowledge rows passed as the certificate's assumptions, by index.
    pub assumptions: Vec<KnowledgeId>,
    /// Program-point semantic axioms, in certificate order. Intrinsic bounds
    /// of the consumer's formed goal follow these rows during verification.
    pub axioms: Vec<KnowledgeId>,
    pub certificate: CertificateEnvelope,
    /// The kernel's acceptance, including whether the mathematical core
    /// judged the certificate or refused a rule family it does not cover.
    pub fact: AcceptedFact,
}

/// A check against scalar applications in the selected target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetCondition {
    Predicate(terminal_psi::ScalarPredicateCondition),
    Range(terminal_semantics::TargetScalarRange),
}

/// What discharged one obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Discharged {
    /// Dataflow across all reaching edges established this nominal membership.
    RetainedMembership,
    /// A typed source Identity checked against its actual mathematical term.
    Identity(equality::Judgment),
    /// A conjunction of same-type integer comparisons, each the truth that
    /// identity of its operands proves.
    Identities(Vec<equality::Judgment>),
    /// The result conserves the declared projection of every listed owned entry claim on all normal returns.
    ConservedContent(Vec<semantic_vocabulary::ClaimId>),
    /// A certificate the kernel accepted.
    Certificate(Evidence),
    /// A `NormalGuarantee` of a theorem over data indexed by values. The
    /// theorem's body is an induction over erased evidence, which no machine
    /// runs; the mathematical signature proves the clause for every value of
    /// the machine's formals and the kernel checks that proof
    /// (`laws::prove_family`). A running machine that cites the theorem
    /// calls it and imports this clause at the citation:
    /// `wiki/spec/proofs/contracts.md`, "Citation and induction": "An
    /// ordinary statement call cites a checked theorem. Establish its
    /// `requires` under exact operand substitution before importing its
    /// `ensures`".
    Law(Box<laws::LawJudgment>),
    /// A ground prerequisite still owed in its actual target closure.
    TargetCondition(Box<TargetCondition>),
    /// A `PublishedGuarantee`: the `NormalGuarantee` of every normal return
    /// edge for this clause was discharged by a certificate, and these are
    /// they. Empty when the machine has no normal return, where the clause
    /// holds vacuously.
    EveryExit(Vec<ObligationId>),
    /// A `DataDomain` clause that a store or a zero establishment was not
    /// shown to keep, with why: the write opens an invariant window.
    /// `wiki/spec/language/dependent_values.md`, "Invariant windows": "A
    /// write known to preserve the default domain keeps it established.
    /// Otherwise the write opens a window on the place, whose actual new
    /// contents remain available to ordinary flow reasoning. The domain must
    /// be proved again at the next consumption point". Nothing is owed at
    /// the write, so this is not a refusal; it is not a discharge either.
    /// The clause is owed at every consumption point the window reaches
    /// open, and each of those has its own verdict in
    /// `MachineDischarge::windows`, under this obligation's identity.
    ///
    /// A zero establishment (`let x: T;`) whose zero value does not satisfy
    /// the clause opens the same debt on storage that holds no valid value
    /// yet: "Zeroing storage is permitted independently of establishing a
    /// value." and "If zero satisfies the default domain, the value is
    /// zero-constructible. Otherwise the type is gated: construction or
    /// checked qualification must establish the domain before observation."
    Window(Box<Refusal>),
    /// A `DataDomain` clause of a store that writes no storage the clause
    /// reads, where the clause was not proved over the place's values: the
    /// clause is as true after the store as before it, so the store opens
    /// no window and closes none. dependent_values.md: "A write known to
    /// preserve the default domain keeps it established." It is a judgment
    /// over the clause's names and the stored place (`Storage::untouched`),
    /// with no certificate.
    Preserved,
    /// A `Loan` that may be formed where it is: no other loan of the same
    /// call overlaps it incompatibly, and a reborrow asks no more access
    /// than its parent holds (`places::loans`). loans.md: "Loan descent,
    /// access attenuation, temporal containment and restoration are
    /// resource judgments. Logical facts cannot create, amplify, transfer,
    /// extend, return, consume or duplicate authority." It is a structural
    /// judgment with no certificate, and the loan ends when its call
    /// returns, so it owes nothing after it.
    Lent,
    /// The canonical finite integer relation and its complete authenticated
    /// private bindings. Every internal edge comparison has a separate kernel
    /// certificate; no Truth proposition stands in for well-foundedness.
    FiniteIntegerRanking(FiniteIntegerRanking),
}

impl Discharged {
    pub const fn certificate(&self) -> Option<&Evidence> {
        match self {
            Self::Certificate(evidence) => Some(evidence),
            Self::Identity(_)
            | Self::Identities(_)
            | Self::Law(_)
            | Self::ConservedContent(_)
            | Self::TargetCondition(_)
            | Self::EveryExit(_)
            | Self::Window(_)
            | Self::Preserved
            | Self::Lent
            | Self::RetainedMembership
            | Self::FiniteIntegerRanking(_) => None,
        }
    }
}

/// One consumption point an open invariant window reaches, and whether the
/// window's clause was proved again there. dependent_values.md: "The domain
/// must be proved again at the next consumption point" and "An unclosed
/// window rejects with both the opening write or storage cast and the
/// failing consumption point."
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowUse {
    /// The `DataDomain` obligation the opening write left unproved
    /// (`Discharged::Window`): the window's identity, and the identity the
    /// certificate is issued under.
    pub opened_by: ObligationId,
    /// The consumption point: the operation, or for a terminator its edge
    /// or block.
    pub at: Construct,
    /// The kernel's acceptance of the clause over what the place holds at
    /// the consumption point. `Err` with reason `Unproved` when a store
    /// opened the window, and with reason `Unestablished` when a zero
    /// establishment did, as the storage then never held a valid value:
    /// either is a compile error of the program.
    pub verdict: Checked<Evidence>,
}

/// One operation or terminator that reads storage, and whether what it
/// reads is established there. The initialization judgment is structural: it
/// has no obligation row, so its verdicts stand beside the obligations'.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StorageUse {
    /// The operation, or for a terminator its edge.
    pub at: Construct,
    /// `Err` with reason `Unestablished` when some path to the use supplies
    /// no established value for a scalar leaf it reads: a compile error of
    /// the program.
    pub verdict: Checked<()>,
}

/// One machine's result.
#[derive(Debug)]
pub struct MachineDischarge {
    /// One verdict per obligation row, indexed by the same `ObligationId`.
    pub verdicts: IdTable<ObligationId, Checked<Discharged>>,
    /// One verdict per use of storage, in block and operation order, a
    /// block's terminator last.
    pub uses: Vec<StorageUse>,
    /// One verdict per consumption point each invariant window reaches
    /// open, in block and operation order.
    pub windows: Vec<WindowUse>,
    /// Joins whose inferred predicate some arrival could not establish. Each
    /// loses its inferred facts; its original declared predicate, if any,
    /// remains mandatory (`joins`).
    pub weakened_joins: Vec<BlockId>,
    /// Each loan that may not be formed, with what it conflicts with. Its
    /// row's verdict is the `Conflict` refusal.
    pub conflicts: Vec<places::ConflictingLoan>,
    /// Validated order counterexamples for unproved order obligations, rendered
    /// with authored names during diagnostic conclusion.
    pub(crate) counterexamples: Vec<(ObligationId, prove::OrderCounterexample)>,
    /// Prepared warning inputs are consumed only by accepted diagnostics.
    /// They never decide a mandatory obligation or storage/loan judgment.
    branch_warnings: branch_warnings::Deferred,
}

/// An authored transition arm whose condition contradicts the facts in force
/// before its branch, while those facts are consistent:
/// `wiki/spec/language/state_contracts.md`, "Unreachable branches": "A
/// checked contradiction between valid premises can establish that a
/// particular arrival is impossible", and "issue an unreachable-branch
/// warning when an authored branch contradicts its machine's entry contract
/// or established source facts". `premises` names the facts cited by the
/// accepted refutation, in authored order with the incoming condition itself
/// left out. It need not be a minimal explanation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImpossibleArm {
    pub block: BlockId,
    pub premises: Vec<Justification>,
}

impl MachineDischarge {
    /// The uses of storage that are not established: each is a rejection of
    /// the program by this route, as an `Unproved` obligation is.
    pub fn unestablished(&self) -> impl Iterator<Item = &Refusal> {
        self.uses
            .iter()
            .filter_map(|used| used.verdict.as_ref().err())
    }
}

#[derive(Debug)]
pub struct Discharge {
    inferred_calls: entry_inputs::InferredCalls,
    inferred_results: Vec<(MachineId, u32, terminal_psi::ContractClause)>,
    pub machines: IdTable<MachineId, MachineDischarge>,
}

impl Discharge {
    /// One seal per discharged `OperationSafety` obligation, at an instruction
    /// or a pre-edge terminator read. Publication saves the seals, with
    /// their complete certificates, in the artifact's operation evidence
    /// (`ObligationEvidenceSeal`).
    pub fn operation_seals(
        &self,
        elaboration: &Elaboration,
    ) -> Checked<Vec<ObligationEvidenceSeal>> {
        let mut seals = Vec::new();
        for (machine, result) in self.machines.iter() {
            let tables = terminal_check_tables::row(
                &elaboration.tables.machines,
                machine,
                machine,
                Construct::Machine,
            )?;
            for (obligation, verdict) in result.verdicts.iter() {
                let Ok(Discharged::Certificate(evidence)) = verdict else {
                    continue;
                };
                let row = terminal_check_tables::row(
                    &tables.obligations,
                    obligation,
                    machine,
                    Construct::Obligation(obligation),
                )?;
                if !matches!(row.kind, ObligationKind::OperationSafety { .. }) {
                    continue;
                }
                let resolve = |rows: &[KnowledgeId]| {
                    rows.iter()
                        .map(|row| {
                            knowledge_proposition(tables, *row).ok_or_else(|| {
                                refusal(
                                    RefusalReason::ForeignIdentity,
                                    machine,
                                    Construct::Obligation(obligation),
                                    "evidence cites a knowledge row with no proposition",
                                )
                            })
                        })
                        .collect::<Checked<Vec<_>>>()
                };
                let seal = ObligationEvidenceSeal::seal(
                    machine,
                    obligation,
                    evidence.goal.clone(),
                    resolve(&evidence.assumptions)?,
                    formed_observation_axioms(&evidence.goal, resolve(&evidence.axioms)?)
                        .into_owned(),
                    evidence.certificate.clone(),
                )
                .map_err(|error| Refusal {
                    reason: RefusalReason::Unsupported,
                    site: terminal_check_tables::RefusalSite::Machine(
                        machine,
                        Construct::Obligation(obligation),
                    ),
                    source_span: None,
                    detail: format!("evidence encoding {error:?}"),
                    obligation: None,
                })?;
                seals.push(seal);
            }
        }
        Ok(seals)
    }
}

/// Decides every obligation of every machine and fills each machine's
/// `knowledge` table. A refusal here concerns the module itself (an identity
/// that does not resolve, knowledge already present); a refusal of one
/// obligation is its verdict.
/// Branch conditions, dispatch bindings and value relations are ordinary
/// premises. Proof replay uses the same preparation as source acceptance.
pub fn discharge(
    elaboration: &mut Elaboration,
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, &[], &[], activity)
}

/// `discharge`, where each machine of `carried` is one stage 04 generated
/// from a generic machine whose check form was proved once. Such a machine
/// takes each certificate from that form, moved into it, and the kernel
/// decides it against the machine's own goal and hypotheses: no search runs
/// for it (generics.md, "Static type equality": the unspecialized body is
/// checked for every admitted use). An obligation for which no carried
/// proof is accepted (a kind the carrier does not move, or a machine that
/// is not the form's body) is decided as in any closed machine, so carrying
/// never accepts what the closed check would not, and never rejects what it
/// accepts.
#[cfg(any(test, feature = "test-support"))]
pub fn discharge_carrying(
    elaboration: &mut Elaboration,
    carried: &[Carried<'_>],
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, carried, &[], activity)
}

/// Read-only fields of `Elaboration` needed while checking machines and
/// holding `ModuleAnalyses<'_>` against `module` alongside `&mut CheckTables`.
pub(crate) struct ElaborationView<'a> {
    pub(crate) module: &'a TerminalModule,
    pub(crate) sources: &'a IdTable<MachineId, terminal_check_tables::program::MachineSources>,
    pub(crate) requirements: &'a [MachineId],
    pub(crate) nominal_calls: &'a [terminal_psi::generic_calls::NominalCallType],
    pub(crate) schemas: &'a [terminal_check_tables::contracts::StaticSchemaQuestion],
    pub(crate) domain_sources: &'a IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
}

pub(crate) struct PreparedDischarge<'l> {
    private_call_sites: Option<std::sync::Arc<entry_inputs::CallSites>>,
    structures: Option<MachineStructures>,
    reusable_analyses: Option<terminal_semantics::ReusableModuleAnalyses>,
    invalidated_analyses: Vec<usize>,
    inhabitation: terminal_semantics::inhabitation::Inhabitation,
    unreached: Unreached,
    law_instances: Vec<MachineId>,
    /// The Identity table of a generic check form with const record
    /// parameters, checked once; `None` for any other module.
    identities: Option<equality::IdentityTables>,
    theorems: Vec<(MachineId, &'l laws::LawJudgment)>,
    inferred_calls: entry_inputs::InferredCalls,
    inferred_results: Vec<(MachineId, u32, terminal_psi::ContractClause)>,
}

pub(crate) fn prepare_discharge<'l>(
    elaboration: &mut Elaboration,
    laws: &'l [laws::LawJudgment],
    identities: Option<&terminal_check_tables::mathematics::IdentityTable>,
    activity: &mut ProofSearchActivity,
) -> Checked<PreparedDischarge<'l>> {
    for boundary in &elaboration.module.interfaces.boundary_machines {
        terminal_semantics::closed_conformances::validate_boundary_result_lifetimes(
            &elaboration.module,
            boundary,
        )
        .and_then(|_| {
            terminal_semantics::references::validate_declared_boundary_reference_outputs(
                &elaboration.module.types.structural_types,
                boundary,
            )
        })
        .map_err(|detail| {
            refusal(
                RefusalReason::Unsupported,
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
    }
    terminal_semantics::references::validate_provider_reference_outputs(&elaboration.module)
        .map_err(|detail| {
            refusal(
                RefusalReason::Unsupported,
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
    let mut scope = prepare_replay(elaboration, activity)?;
    let elaboration = scope.source();
    minted::width_questions_are_minted(elaboration)?;
    operational::judge(elaboration)?;
    terminal_semantics::nominal_cleanup::validate_normal_returns(&elaboration.module).map_err(
        |detail| {
            refusal(
                RefusalReason::Unsupported,
                elaboration
                    .module
                    .machines
                    .first()
                    .map(|machine| machine.id)
                    .unwrap_or_else(|| MachineId::new(1).expect("one is nonzero")),
                Construct::Machine,
                detail,
            )
        },
    )?;
    // Results before inputs: what a helper returns is a fact its caller
    // may pass on to the next private helper, whose inferred input
    // condition is described from the caller's facts.
    // And once more after inputs: a helper that omits `requires` was
    // summarized under no input, and what it returns because of the input
    // its callers establish is a further clause. A summary already in the
    // contract is not added twice.
    let diagnostic = elaboration
        .module
        .machines
        .first()
        .map(|machine| machine.id)
        .unwrap_or_else(|| MachineId::new(1).expect("one is a machine identity"));
    let inhabitation = prepare_inhabitation(&elaboration.module, diagnostic)?;
    let mut unreached = Unreached::new(elaboration);
    scope.infer_results(&mut unreached, &inhabitation, activity)?;
    scope.infer_inputs(&mut unreached, &inhabitation, activity)?;
    result_summaries::infer(&mut scope, &mut unreached, &inhabitation, activity, true)?;
    scope.infer_crash_routes(&mut unreached, &inhabitation, activity)?;
    scope.finalize_callable_refinements(activity)?;
    let mut law_instances = scope
        .source()
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.bindings)
        .flat_map(|binding| &binding.members)
        .flat_map(|member| member.instances.iter().map(|instance| instance.machine))
        .collect::<Vec<_>>();
    law_instances.sort_unstable();
    if !law_instances.is_empty() {
        static_contracts::admit(scope.source())?;
    }
    // Each machine that is the theorem of a proved law, with that law, in
    // machine order.
    let theorems: Vec<(MachineId, &laws::LawJudgment)> = scope
        .source()
        .machines
        .iter()
        .flat_map(|(id, symbol)| {
            laws.iter()
                .filter(move |law| law.theorem == Some(*symbol))
                .map(move |law| (id, law))
        })
        .collect();
    let identities =
        identities.map(|table| equality::check_identity_table(&scope.source().module, table));
    let private_call_sites = scope.private_call_sites.take();
    let (inferred_calls, inferred_results, structures, reusable_analyses, mut invalidated_analyses) =
        scope.into_inferred();
    invalidated_analyses.sort_unstable();
    invalidated_analyses.dedup();
    Ok(PreparedDischarge {
        private_call_sites,
        structures,
        reusable_analyses,
        invalidated_analyses,
        inhabitation,
        unreached,
        law_instances,
        identities,
        theorems,
        inferred_calls,
        inferred_results,
    })
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn finish_discharge<'m>(
    view: ElaborationView<'m>,
    checking: &mut terminal_check_tables::CheckTables,
    prepared: PreparedDischarge<'_>,
    carried: &[Carried<'_>],
    verified: Option<&'m VerifiedAffine>,
    analyses: &'m terminal_semantics::ModuleAnalyses<'_>,
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    let PreparedDischarge {
        private_call_sites,
        structures,
        reusable_analyses: _,
        invalidated_analyses: _,
        inhabitation,
        unreached,
        law_instances,
        identities,
        theorems,
        inferred_calls,
        inferred_results,
    } = prepared;
    let module = view.module;
    analyses.package_sites().map_err(|detail| Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Program,
        source_span: None,
        detail: detail.to_owned(),
        obligation: None,
    })?;
    let mut formed = formation::FormedModule::new(
        module,
        view.nominal_calls,
        view.schemas,
        view.domain_sources,
    );
    formed.private_call_sites = private_call_sites.as_deref();
    formed.structures = structures.as_ref();
    let inputs = machine_inputs::PreparedMachineInputs::new(
        module,
        view.sources,
        &checking.machines,
        view.requirements,
        carried,
    );
    // Observe the same immutable type family used by inference above. The
    // existing module-scoped exclusion graph serves every machine; only this
    // borrowed declaration view is needed beside it for projected paths.
    let empty_contracts = terminal_semantics::inhabitation::TerminalContracts::new(
        module.types.structural_types.iter(),
    );
    // Each machine's borrowed-storage replay reaches the same callees; the
    // module replays each of them once for all its machines. The analyses
    // and the cleanup catalog describe the module alone, so every machine
    // check reads the same ones. The analyses must be the module's own: a
    // bundle over another module would answer about other bodies.
    if !std::ptr::eq(analyses.module(), module) {
        let first = module
            .machines
            .first()
            .map_or(MachineId::new(1).expect("one is nonzero"), |machine| {
                machine.id
            });
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            first,
            Construct::Machine,
            "the machine checks received the analyses of another module",
        ));
    }
    let summaries = ModuleReplays {
        analyses,
        borrowed_storage: terminal_semantics::descriptor_results::ModuleSummaries::borrowed_storage(
            module,
            formed.nominal_calls(),
        ),
        cleanup_catalog: owned_cleanup::Catalog::new(module),
        received_claims: verified.map_or(&[][..], |verified| verified.claims.as_slice()),
    };
    let machines =
        machine_batch::check(&mut checking.machines, activity, |id, tables, activity| {
            // A requirement has a contract and no body, so nothing about it is
            // decided here. Its guarantees are each selected implementation's to
            // prove; leaving them without a verdict would read as vacuously held.
            let inputs = inputs.for_machine(id)?;
            if inputs.requirement {
                return Ok(MachineDischarge {
                    verdicts: tables.obligations.map(|obligation, _| {
                        Err(refusal(
                            RefusalReason::Unsupported,
                            id,
                            Construct::Obligation(obligation),
                            "a requirement's guarantee is proved by each implementation, not here",
                        ))
                    }),
                    uses: Vec::new(),
                    windows: Vec::new(),
                    weakened_joins: Vec::new(),
                    conflicts: Vec::new(),
                    counterexamples: Vec::new(),
                    branch_warnings: branch_warnings::Deferred::default(),
                });
            }
            let lowered = terminal_machine(&module.machines, id, id)?;
            let beyond = unreached.values(lowered, tables);
            let proved = &theorems[theorems.partition_point(|(machine, _)| *machine < id)
                ..theorems.partition_point(|(machine, _)| *machine <= id)];
            let borrow_ends = verified.map(|verified| {
                let ends = &verified.borrow_ends;
                ends.binary_search_by_key(&id, |(machine, _)| *machine)
                    .map_or(&[][..], |position| ends[position].1.as_slice())
            });
            machine(
                formed,
                &inhabitation,
                id,
                tables,
                &beyond,
                inputs.carried.map(|position| &carried[position]),
                inputs.branches,
                equality::LawScope {
                    instances: &law_instances,
                    identities: identities.as_ref(),
                },
                proved,
                &empty_contracts,
                &summaries,
                borrow_ends,
                activity,
            )
        })?;
    Ok(Discharge {
        machines,
        inferred_calls,
        inferred_results,
    })
}

pub(crate) fn publish_rankings(
    module: &mut TerminalModule,
    discharges: &IdTable<MachineId, MachineDischarge>,
) -> Checked<()> {
    for machine in &mut module.machines {
        if machine.ranked_scc.is_none() {
            continue;
        }
        let discharge =
            terminal_check_tables::row(discharges, machine.id, machine.id, Construct::Machine)?;
        rankings::publish_comparisons(machine, discharge)?;
    }
    Ok(())
}

/// `laws` are the laws the mathematical signature proved. A machine of the
/// elaboration that one of them is the theorem of takes that law as the
/// proof of the clause it states (`Discharged::Law`).
pub(crate) fn discharge_inner(
    elaboration: &mut Elaboration,
    carried: &[Carried<'_>],
    laws: &[laws::LawJudgment],
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    let mut prepared = prepare_discharge(elaboration, laws, None, activity)?;
    let reusable = prepared.reusable_analyses.take();
    let invalidated = std::mem::take(&mut prepared.invalidated_analyses);
    let module = &elaboration.module;
    let analyses =
        ReplayScope::build_analyses(module, &elaboration.nominal_calls, reusable, &invalidated)
            .map_err(|error| {
                refusal(
                    RefusalReason::Unsupported,
                    error.machine(),
                    error
                        .operation(module)
                        .map(Construct::Operation)
                        .unwrap_or(Construct::Machine),
                    &error.in_module(module),
                )
            })?;
    let discharged = finish_discharge(
        ElaborationView {
            module: &elaboration.module,
            sources: &elaboration.sources,
            requirements: &elaboration.requirements,
            nominal_calls: &elaboration.nominal_calls,
            schemas: &elaboration.static_schemas,
            domain_sources: &elaboration.domain_sources,
        },
        &mut elaboration.tables,
        prepared,
        carried,
        None,
        &analyses,
        activity,
    )?;
    drop(analyses);
    publish_rankings(&mut elaboration.module, &discharged.machines)?;
    Ok(discharged)
}

/// Values that have no defining operation in the machine that names them and
/// still stand for one the integer rules do not reach (`prove::reach`): a
/// formal whose input condition was inferred from a caller's unreached
/// actual, and the result of a call to a private helper whose body returns
/// an unreached value. A goal that depends on one is `Incomplete` when it is
/// not proved, as it would be were the operation in the same machine.
///
/// Only inferred conditions carry this across a call. A written contract is
/// the program's own claim: an arrival or a return that cannot establish it
/// is judged where the operation is, and a caller that needs more than the
/// contract states is rejected.
pub(crate) struct Unreached {
    formals: IdTable<MachineId, Vec<ValueId>>,
    results: IdTable<MachineId, bool>,
}

impl Unreached {
    fn new(elaboration: &Elaboration) -> Self {
        Self {
            formals: elaboration.tables.machines.map(|_, _| Vec::new()),
            results: elaboration.tables.machines.map(|_, _| false),
        }
    }

    /// The unreached values of the machine `lowered`: its marked formals and
    /// the results of its calls of marked helpers.
    pub(crate) fn values(&self, lowered: &TerminalMachine, tables: &MachineTables) -> Vec<ValueId> {
        let mut values = self.formals.get(lowered.id).cloned().unwrap_or_default();
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && self.results.get(callee) == Some(&true)
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                values.push(result);
            }
        }
        values
    }

    pub(crate) fn mark_formal(&mut self, machine: MachineId, formal: ValueId) {
        if let Some(formals) = self.formals.get_mut(machine)
            && !formals.contains(&formal)
        {
            formals.push(formal);
        }
    }

    pub(crate) fn mark_result(&mut self, machine: MachineId) -> bool {
        self.results
            .get_mut(machine)
            .is_some_and(|result| !std::mem::replace(result, true))
    }
}

fn refusal(
    reason: RefusalReason,
    machine: MachineId,
    concerns: Construct,
    detail: &str,
) -> Refusal {
    Refusal {
        reason,
        site: terminal_check_tables::RefusalSite::Machine(machine, concerns),
        source_span: None,
        detail: detail.to_owned(),
        obligation: None,
    }
}

fn terminal_machine(
    machines: &[TerminalMachine],
    id: MachineId,
    from: MachineId,
) -> Checked<&TerminalMachine> {
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| machines.get(position))
        .filter(|machine| machine.id == id)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                from,
                Construct::Machine,
                "machine is not at its position in the module",
            )
        })
}

#[allow(clippy::too_many_arguments)]
fn machine(
    formed: formation::FormedModule<'_>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    id: MachineId,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    carried: Option<&Carried<'_>>,
    branches: &[terminal_check_tables::program::Branch],
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    summaries: &ModuleReplays<'_, '_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    activity: &mut ProofSearchActivity,
) -> Checked<MachineDischarge> {
    let module = formed.source();
    terminal_machine(&module.machines, id, id)?;
    if !tables.knowledge.is_empty() {
        return Err(refusal(
            RefusalReason::Unsupported,
            id,
            Construct::Machine,
            "knowledge rows already present",
        ));
    }
    let (prepared, mut discharge) = with_prepared_machine(
        formed,
        None,
        id,
        tables,
        inhabitation,
        minted::ClaimRows::Module(summaries),
        |prepared, tables| {
            check_prepared_machine(
                prepared,
                summaries.analyses,
                inhabitation,
                tables,
                unreached,
                carried,
                law_instances,
                proved,
                empty_contracts,
                borrow_ends,
                activity,
            )
        },
    )?;
    if !branches.is_empty() {
        discharge.branch_warnings = branch_warnings::Deferred::new(prepared.structure);
    }
    Ok(discharge)
}

/// `analyses` are those of `prepared`'s module (`finish_discharge` checks
/// it), so the semantic judgments below read the descriptor rows the module's
/// other checks already adapted.
#[allow(clippy::too_many_arguments)]
fn check_prepared_machine(
    mut prepared: PreparedMachine<'_, '_>,
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    tables: &mut MachineTables,
    unreached: &[ValueId],
    carried: Option<&Carried<'_>>,
    law_instances: equality::LawScope<'_>,
    proved: &[(MachineId, &laws::LawJudgment)],
    empty_contracts: &terminal_semantics::inhabitation::TerminalContracts<'_>,
    borrow_ends: Option<&[(EdgeId, PlaceId)]>,
    activity: &mut ProofSearchActivity,
) -> Checked<MachineDischarge> {
    let mut decided: Vec<Option<Checked<Discharged>>> =
        (0..tables.obligations.len()).map(|_| None).collect();
    let (module, id) = (prepared.module, prepared.id);
    for (index, verdict) in membership_tests::judge(analyses, id, prepared.graph, tables)? {
        decided[index] = Some(verdict);
    }
    // Loans are judged by structure, not proved (`places::loans`).
    let (lent, conflicts) =
        prepared
            .storage
            .loans(prepared.references, analyses, tables, borrow_ends)?;
    for (obligation, verdict) in lent {
        let slot = decided
            .get_mut(usize::try_from(obligation.get() - 1).unwrap_or(usize::MAX))
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "a loan row past the end of this machine",
                )
            })?;
        *slot = Some(verdict.map(|()| Discharged::Lent));
    }
    // Declared block invariants (a loop head's, the `requires` of the
    // machine lowered beneath it) and inferred join predicates are one kind
    // of row: each is known from its block's entry on and is proved on every
    // arrival before it may justify anything downstream (fact_validity.md:
    // "Every arrival must check before the destination predicate can justify
    // downstream obligations."). A declared one holds because every arrival
    // proves it, and the closure is accepted only when every obligation is
    // discharged (`judge`).
    let mut counterexamples = Vec::new();
    let weakened_joins = prepared.check_joins(
        tables,
        Some(&mut decided),
        Some(&mut counterexamples),
        unreached,
        law_instances,
        activity,
    )?;
    let PreparedMachine {
        lowered,
        types,
        graph,
        context,
        ranking_bindings,
        storage,
        ref mut references,
        ..
    } = prepared;
    // Certificates next; a published clause is then decided from its exits.
    // A machine stage 04 generated takes each one its generic form proved,
    // and searches only where none is carried (`discharge_carrying`).
    let carrier = carried.and_then(|carried| carried.carrier(tables, lowered, module));
    let mut layout_conditions = terminal_semantics::layout_call_conditions_in(analyses, lowered)
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?
        .into_iter()
        .peekable();
    let mut target_ranges = terminal_semantics::target_scalar_ranges_in(analyses, lowered, types)
        .map_err(|detail| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                detail,
            )
        })?
        .into_iter()
        .peekable();
    let content_returns =
        terminal_semantics::content_transformations::forwarding::checked_returns_in(
            analyses, lowered,
        )
        .map_err(|failure| match failure.unproved {
            Some(obligation) => unproved_conservation(id, obligation, failure.detail),
            None => refusal(
                RefusalReason::Unestablished,
                id,
                Construct::Machine,
                failure.detail,
            ),
        })?;
    let mut knowledge = KnowledgeIndex::new(graph, tables)?;
    let has_call_congruence = tables
        .knowledge
        .iter()
        .any(|(_, row)| matches!(row.justification, Justification::CallCongruence { .. }));
    let identity_known = tables
        .knowledge
        .iter()
        .any(|(_, row)| tables.propositions.is_declaration_identity(row.proposition));
    let can_parallelize_obligations = worker_budget::current_workers() > 1
        && activity.has_constant_search_budget()
        && carrier.is_none()
        && !has_call_congruence
        && !identity_known;
    let mut parallel_obligations: Vec<(usize, ObligationId, ProgramPoint, Proposition)> =
        Vec::new();
    for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
        if decided[index].is_some() {
            continue;
        }
        if let ObligationKind::PublishedGuarantee { .. } = row.kind {
            continue;
        }
        if let ObligationKind::WellFoundedness { component } = row.kind {
            decided[index] = Some(
                rankings::well_founded(lowered, ranking_bindings, obligation, component)
                    .map(Discharged::FiniteIntegerRanking),
            );
            continue;
        }
        if layout_conditions
            .peek()
            .is_some_and(|(target, _)| *target == obligation)
            && let Some((_, condition)) = layout_conditions.next()
        {
            if !matches!(row.kind, ObligationKind::CallRequirement { .. }) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "layout condition names a different obligation",
                ));
            }
            decided[index] = Some(Ok(Discharged::TargetCondition(Box::new(
                TargetCondition::Predicate(condition),
            ))));
            continue;
        }
        if target_ranges
            .peek()
            .is_some_and(|range| range.obligation == obligation)
            && let Some(range) = target_ranges.next()
        {
            if !matches!(row.kind, ObligationKind::OperationSafety { .. }) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Obligation(obligation),
                    "target arithmetic range names a different obligation",
                ));
            }
            decided[index] = Some(Ok(Discharged::TargetCondition(Box::new(
                TargetCondition::Range(range),
            ))));
            continue;
        }
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && let Ok(index_in_returns) =
                content_returns.binary_search_by_key(&(clause as usize), |&(ordinal, _)| ordinal)
        {
            decided[index] = Some(Ok(Discharged::ConservedContent(
                content_returns[index_in_returns].1.clone(),
            )));
            continue;
        }
        // A theorem over indexed data: the signature proved this clause.
        if let ObligationKind::NormalGuarantee { clause, .. } = row.kind
            && let Some((_, law)) = proved.iter().find(|(_, law)| law.clause == clause)
        {
            decided[index] = Some(Ok(Discharged::Law(Box::new((*law).clone()))));
            continue;
        }
        let formed_goal = goal(
            module,
            lowered,
            (storage, references),
            id,
            obligation,
            &row.kind,
            tables,
            types,
            ranking_bindings,
        );
        if can_parallelize_obligations
            && let Ok(goal) = &formed_goal
            && !matches!(goal, Proposition::DeclarationIdentity(clause) if !clause.is_float_meaning())
        {
            parallel_obligations.push((index, obligation, row.created_at, goal.clone()));
            continue;
        }
        let verdict = formed_goal.and_then(|goal| {
            let mut certify = |goal| {
                decide_indexed(
                    context,
                    graph,
                    tables,
                    &mut knowledge,
                    id,
                    obligation,
                    row.created_at,
                    goal,
                    unreached,
                    activity,
                    Some(&mut counterexamples),
                )
                .map(Discharged::Certificate)
            };
            if let Proposition::DeclarationIdentity(clause) = &goal
                && !clause.is_float_meaning()
            {
                return decide_identity(clause, certify, || match row.kind {
                    ObligationKind::NormalGuarantee { exit, .. } => {
                        let mut at_exit = storage.at_return(
                            references,
                            tables,
                            exit,
                            Construct::Obligation(obligation),
                        )?;
                        equality::discharge(
                            module,
                            lowered,
                            tables,
                            graph,
                            storage,
                            row.created_at,
                            obligation,
                            clause,
                            law_instances.instances,
                            law_instances.identities,
                            &mut at_exit,
                        )
                        .map(Discharged::Identity)
                    }
                    _ => equality::discharge(
                        module,
                        lowered,
                        tables,
                        graph,
                        storage,
                        row.created_at,
                        obligation,
                        clause,
                        law_instances.instances,
                        law_instances.identities,
                        &mut storage.at_entry(references, tables),
                    )
                    .map(Discharged::Identity),
                });
            }
            if let Some(carry) = &carrier
                && let Ok(evidence) = carry.certify(
                    context,
                    graph,
                    obligation,
                    &row.kind,
                    row.created_at,
                    goal.clone(),
                )
            {
                return Ok(Discharged::Certificate(evidence));
            }
            // A truth value an earlier call of a user comparison returned is
            // that comparison's application, which an equality over the same
            // application proves (`contracts.md#equality-bridges-and-comparison-facts`).
            // `v` is the claim `v == true` and `!v` is `v == false`.
            let truth = match &goal {
                Proposition::Equal(left, right) => Some((left.clone(), right.clone())),
                Proposition::Implication {
                    premise,
                    conclusion,
                } if **conclusion == Proposition::Falsehood => match &**premise {
                    Proposition::Equal(left, ScalarTerm::Boolean(true)) => {
                        Some((left.clone(), ScalarTerm::Boolean(false)))
                    }
                    _ => None,
                },
                _ => None,
            };
            let boolean = |term: ScalarTerm| ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Scalar(term),
            };
            // `x == y` over one builtin integer type is the truth of that
            // comparison, which identity of its operands proves
            // (contracts.md: "Conversely, that identity establishes that the
            // same comparison is true"), and so is `x == y` over `bool`. A
            // conjunction of such comparisons, as a synthesized record
            // comparison states, is proved one comparison at a time.
            let identical_truth = |part: &Proposition| match part {
                Proposition::Equal(left, right)
                    if let (ScalarType::Integer(scalar_type), ScalarType::Integer(other)) =
                        (left.scalar_type(), right.scalar_type())
                        && scalar_type == other
                        && !scalar_type.is_address() =>
                {
                    Some(ClauseIdentity {
                        values: vec![
                            boolean(ScalarTerm::IntegerEqual {
                                scalar_type,
                                left: Box::new(left.clone()),
                                right: Box::new(right.clone()),
                            }),
                            boolean(ScalarTerm::Boolean(true)),
                        ],
                        left: 0,
                        right: 1,
                    })
                }
                // Two Booleans are equal exactly when they are identical.
                Proposition::Equal(left, right)
                    if left.scalar_type() == ScalarType::Boolean
                        && right.scalar_type() == ScalarType::Boolean =>
                {
                    Some(ClauseIdentity {
                        values: vec![boolean(left.clone()), boolean(right.clone())],
                        left: 0,
                        right: 1,
                    })
                }
                _ => None,
            };
            let comparisons = match truth {
                Some((left, right))
                    if left.scalar_type() == ScalarType::Boolean
                        && right.scalar_type() == ScalarType::Boolean
                        && has_call_congruence =>
                {
                    vec![ClauseIdentity {
                        values: vec![boolean(left), boolean(right)],
                        left: 0,
                        right: 1,
                    }]
                }
                _ if identity_known => match &goal {
                    Proposition::Conjunction(parts) => parts
                        .iter()
                        .map(identical_truth)
                        .collect::<Option<Vec<_>>>()
                        .unwrap_or_default(),
                    part => identical_truth(part).into_iter().collect(),
                },
                _ => Vec::new(),
            };
            let decided = certify(goal);
            match decided {
                Err(unproved)
                    if matches!(unproved.reason, RefusalReason::Unproved(_))
                        && !comparisons.is_empty() =>
                {
                    let mut identities = Vec::with_capacity(comparisons.len());
                    for clause in &comparisons {
                        let identity = match row.kind {
                            ObligationKind::NormalGuarantee { exit, .. } => {
                                let mut at_exit = storage.at_return(
                                    references,
                                    tables,
                                    exit,
                                    Construct::Obligation(obligation),
                                )?;
                                equality::discharge(
                                    module,
                                    lowered,
                                    tables,
                                    graph,
                                    storage,
                                    row.created_at,
                                    obligation,
                                    clause,
                                    law_instances.instances,
                                    law_instances.identities,
                                    &mut at_exit,
                                )
                            }
                            _ => equality::discharge(
                                module,
                                lowered,
                                tables,
                                graph,
                                storage,
                                row.created_at,
                                obligation,
                                clause,
                                law_instances.instances,
                                law_instances.identities,
                                &mut storage.at_entry(references, tables),
                            ),
                        };
                        identities.push(identity.map_err(|_| unproved.clone())?);
                    }
                    Ok(match <[_; 1]>::try_from(identities) {
                        Ok([identity]) => Discharged::Identity(identity),
                        Err(identities) => Discharged::Identities(identities),
                    })
                }
                decided => decided,
            }
        });
        decided[index] = Some(verdict);
    }
    if parallel_obligations.len() >= 64 && activity.has_constant_search_budget() {
        use rayon::prelude::*;
        let mut results: Vec<_> = parallel_obligations
            .into_par_iter()
            .with_max_len(1)
            .map_init(
                || KnowledgeIndex::new(graph, tables),
                |knowledge, (index, obligation, created_at, goal)| {
                    let mut local_activity = activity.continuation();
                    let mut local_counterexamples = Vec::new();
                    let verdict = match knowledge {
                        Ok(knowledge) => decide_indexed(
                            context,
                            graph,
                            tables,
                            knowledge,
                            id,
                            obligation,
                            created_at,
                            goal,
                            unreached,
                            &mut local_activity,
                            Some(&mut local_counterexamples),
                        )
                        .map(Discharged::Certificate),
                        Err(refused) => Err(refused.clone()),
                    };
                    (index, verdict, local_activity, local_counterexamples)
                },
            )
            .collect();
        for (_, _, local_activity, _) in &mut results {
            activity.record_continuation_work(local_activity);
        }
        for (index, verdict, local_activity, local_counterexamples) in results {
            activity.finish_continuation(local_activity);
            counterexamples.extend(local_counterexamples);
            decided[index] = Some(verdict);
        }
    } else {
        for (index, obligation, created_at, goal) in parallel_obligations {
            let verdict = decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                obligation,
                created_at,
                goal,
                unreached,
                activity,
                Some(&mut counterexamples),
            )
            .map(Discharged::Certificate);
            decided[index] = Some(verdict);
        }
    }
    rankings::settle_comparisons(
        lowered,
        ranking_bindings,
        &mut decided,
        |obligation, edge, goal| {
            decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                obligation,
                ProgramPoint::Edge(edge),
                goal,
                unreached,
                activity,
                Some(&mut counterexamples),
            )
        },
    )?;
    if layout_conditions.next().is_some() || target_ranges.next().is_some() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            "target condition lost its checked obligation",
        ));
    }
    // Published guarantees read normal-return verdicts, so finish that last
    // dependency pass before moving any certificate out of this table. Once
    // it is complete, settlement owns each result; no duplicate proof tree
    // or intermediate verdict table is needed.
    for (index, (obligation, row)) in tables.obligations.iter().enumerate() {
        if decided[index].is_none()
            && let ObligationKind::PublishedGuarantee { clause } = row.kind
        {
            decided[index] = Some(published(
                tables,
                prepared.normal_guarantees,
                id,
                obligation,
                clause,
                &decided,
            ));
        }
    }
    // A store or a zero establishment that was not shown to keep a clause
    // does not fail: it opens an invariant window, and the clause is owed
    // at the consumption points the window reaches (dependent_values.md,
    // "Invariant windows"). A construction makes a value and must prove its
    // clauses where it stands, so its unproved clause stays a refusal.
    let mut windows: Vec<places::Window> = Vec::new();
    let mut restoring: Vec<(places::Owner, OperationId)> = Vec::new();
    let mut settled = IdTable::default();
    for ((obligation, row), verdict) in tables.obligations.iter().zip(decided) {
        let verdict = verdict.unwrap_or_else(|| {
            Err(refusal(
                RefusalReason::Unsupported,
                id,
                Construct::Obligation(obligation),
                "obligation left undecided",
            ))
        });
        let ObligationKind::DataDomain { operation, clause } = row.kind else {
            settled.push(verdict);
            continue;
        };
        let concerns = Construct::Obligation(obligation);
        let stores = storage.store(operation)?;
        let zeroes = storage.zero_establishment(operation)?;
        settled.push(match verdict {
            // data_and_literals.md: "Construction and every restoring write
            // prove the owning default-domain clauses."
            Ok(Discharged::Certificate(evidence)) if stores => {
                let owner = storage.owner(operation, clause, concerns)?;
                restoring.push((
                    storage
                        .capture_owner(references, operation, owner, concerns)?
                        .owner,
                    operation,
                ));
                Ok(Discharged::Certificate(evidence))
            }
            Err(unproved)
                if matches!(unproved.reason, RefusalReason::Unproved(_)) && (stores || zeroes) =>
            {
                let owner = storage.owner(operation, clause, concerns)?;
                if stores && storage.untouched(references, operation, &owner, concerns)? {
                    Ok(Discharged::Preserved)
                } else {
                    let captured = storage.capture_owner(references, operation, owner, concerns)?;
                    windows.push(places::Window {
                        obligation,
                        opened_by: operation,
                        owner: captured.owner,
                        backing: captured.backing,
                        initial: zeroes,
                        restored: Vec::new(),
                    });
                    Ok(Discharged::Window(Box::new(unproved)))
                }
            }
            verdict => verdict,
        });
    }
    for window in &mut windows {
        window.restored = restoring
            .iter()
            .filter(|(owner, _)| *owner == window.owner)
            .map(|(_, operation)| *operation)
            .collect();
    }
    // A store not shown to keep a clause while that clause's window on the
    // same place is already open opens no second window: the window stays
    // open and the store only changes the contents it holds
    // (dependent_values.md: "whose actual new contents remain available to
    // ordinary flow reasoning"). Its consumption points are the first
    // window's, which names the write that opened it. Zeroed storage is the
    // exception: a store into it makes the leaf hold a written value, so a
    // store that does not keep the clause keeps its own window.
    let mut opened: Vec<places::Window> = Vec::with_capacity(windows.len());
    for window in windows {
        let mut within = false;
        for earlier in &opened {
            if !earlier.initial
                && earlier.owner == window.owner
                && storage.open_before(references, tables, earlier, window.opened_by)?
            {
                within = true;
                break;
            }
        }
        if !within {
            opened.push(window);
        }
    }
    let windows = opened;
    let (mut uses, case_goals) = storage.uses(references, tables, empty_contracts, inhabitation)?;
    for goal in case_goals {
        let proved = decide_case_goal(context, graph, tables, &mut knowledge, id, &goal, activity)?;
        if !proved
            && let Some(used) = uses
                .iter_mut()
                .find(|used| used.at == goal.at && used.verdict.is_ok())
        {
            used.verdict = Err(places::unproved_payload_case(id, goal.at));
        }
    }
    // Byte-domain establishments are judged from their actual source at the
    // producer, including qualified transfers whose result is never consumed.
    for judged in storage.byte_predicate_establishments(module, references)? {
        match uses.iter_mut().find(|used| used.at == judged.at) {
            Some(used) if used.verdict.is_ok() => used.verdict = judged.verdict,
            Some(_) => {}
            None => uses.push(judged),
        }
    }
    let mut closures = Vec::new();
    for consumption in storage.consumptions(references, tables, &windows)? {
        let window = windows.get(consumption.window).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                consumption.at,
                "a consumption names no window",
            )
        })?;
        let proved = consumption.goal.and_then(|goal| {
            decide_indexed(
                context,
                graph,
                tables,
                &mut knowledge,
                id,
                window.obligation,
                consumption.point,
                goal,
                unreached,
                activity,
                None,
            )
        });
        let verdict = match proved {
            // Zeroed storage of a gated type that is observed before its
            // domain holds was never an established value: the use itself
            // is unestablished, which is the initialization judgment's
            // verdict on it.
            Err(unproved)
                if window.initial && matches!(unproved.reason, RefusalReason::Unproved(_)) =>
            {
                let unestablished = Refusal {
                    reason: RefusalReason::Unestablished,
                    site: terminal_check_tables::RefusalSite::Machine(id, consumption.at),
                    source_span: None,
                    detail: format!(
                        "zeroed storage of a gated type is used before its requires holds: {}",
                        unproved.detail
                    ),
                    obligation: None,
                };
                let used = uses
                    .iter_mut()
                    .find(|used| used.at == consumption.at)
                    .ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            consumption.at,
                            "a consumption point is no use of storage",
                        )
                    })?;
                if used.verdict.is_ok() {
                    used.verdict = Err(unestablished.clone());
                }
                Err(unestablished)
            }
            proved => proved,
        };
        closures.push(WindowUse {
            opened_by: window.obligation,
            at: consumption.at,
            verdict,
        });
    }
    Ok(MachineDischarge {
        verdicts: settled,
        uses,
        windows: closures,
        weakened_joins,
        conflicts,
        counterexamples,
        branch_warnings: branch_warnings::Deferred::default(),
    })
}

/// Fills one machine's knowledge table from its lowered form: entry
/// `requires`, result equations and field-read equations, branch
/// conditions, dispatch bindings and callee guarantees.
fn form_body_facts<'a>(
    module: &TerminalModule,
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
) -> Checked<()> {
    let edge_entries = owned_cleanup::edge_entry_points(lowered, tables)?;
    // A sum holds exactly one case at each boundary its case is named at.
    for (point, after, premise) in storage.case_name_premises(tables)? {
        push_knowledge(
            tables,
            premise,
            point,
            match after {
                None => Justification::FormalType,
                Some(call) => Justification::OperationSemantics(call),
            },
        );
    }
    // Each readable record formal of the machine or of a loop head arrived
    // as a member of its type's domain, so the clauses of that type hold of
    // its entry contents, including a clause that relates several fields.
    for (block, premise) in storage.entry_type_premises(references, tables)? {
        push_knowledge(
            tables,
            premise,
            ProgramPoint::BlockEntry(block),
            Justification::FormalType,
        );
    }
    for block in &lowered.blocks {
        for operation in &block.operations {
            if let Some(equation) = result_equation(module, lowered, operation, types)? {
                push_knowledge(
                    tables,
                    equation,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            if let terminal_psi::OperationKind::ReadScalarApplication { application } =
                operation.kind
                && let Some(result) = operation.result.scalar_ref()
                && let Some(bound) = terminal_semantics::layout_observation_bound(
                    &module.scalars.scalar_applications,
                    &ScalarTerm::Application {
                        application,
                        scalar_type: result.scalar_type,
                    },
                )
            {
                push_knowledge(
                    tables,
                    bound,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            // A field read's result is a fresh value; what it equals comes
            // from the write log, not from the operation alone.
            if let Some(equation) = storage.read_equation(references, tables, operation)? {
                push_knowledge(
                    tables,
                    equation,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
            // Storage operations establish constraints on the specific
            // versions they observe or produce.
            for premise in storage
                .read_premises(references, tables, operation)?
                .into_iter()
                .chain(storage.returned_type_premises(references, tables, operation)?)
                .chain(storage.subslice_predicate_premises(references, tables, operation)?)
            {
                push_knowledge(
                    tables,
                    premise,
                    ProgramPoint::AfterOperation(operation.id),
                    Justification::OperationSemantics(operation.id),
                );
            }
        }
        // A conditional's condition holds on its true edge and fails on its
        // false edge. Only a block that edge alone enters is dominated by it.
        if let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &block.terminator
        {
            for (edge, holds) in [(when_true.edge, true), (when_false.edge, false)] {
                push_knowledge(
                    tables,
                    Proposition::Equal(
                        ScalarTerm::value(*condition, ScalarType::Boolean),
                        ScalarTerm::Boolean(holds),
                    ),
                    edge_entries.get(edge).copied().ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Edge(edge),
                            "branch has no exact source edge point",
                        )
                    })?,
                    Justification::BranchCondition { edge, holds },
                );
            }
        }
    }
    // What each edge of a dispatch binds: its payload parameters, each
    // equal to what the payload leaf holds, and each under the clauses the
    // type of that storage states of it, as a payload read would be. The
    // rows hold because that edge was taken and are available on it.
    for block in &lowered.blocks {
        for (edge, selected) in storage.excluded_dispatch_cases(references, tables, block)? {
            push_knowledge(
                tables,
                Proposition::Falsehood,
                ProgramPoint::Edge(edge),
                Justification::ExcludedDispatchCase { edge, selected },
            );
        }
        let equations = storage
            .payload_equations(references, tables, block)?
            .into_iter()
            .chain(storage.dispatch_case_names(references, tables, block)?);
        let premises = storage.payload_premises(references, tables, block)?;
        for (edge, proposition) in equations.chain(
            premises
                .into_iter()
                .map(|(edge, _, premise)| (edge, premise)),
        ) {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::Edge(edge),
                Justification::DispatchBinding { edge },
            );
        }
    }
    Ok(())
}

/// Inference can strengthen a machine's entry or a callee's result. Bind those
/// clauses in the current module after installing the fixed body facts.
fn fill_contract_facts<'a>(
    module: &TerminalModule,
    id: MachineId,
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
) -> Checked<()> {
    theorems::fill(module, id, tables, (storage, &mut *references))?;
    for (clause, proposition) in lowered.contract.requires.iter().enumerate() {
        let mut premises =
            entry_snapshot_conjuncts(proposition, &mut storage.at_entry(references, tables))
                .map_err(|unbound| unbound.refusal(id, Construct::Machine))?;
        // A clause over a shared input's cell is also stated over the input
        // itself, so a call that selects the cell with an equal value of
        // another identity reads the same term (`at_entry_over_shared_inputs`).
        // Both forms state the one clause at entry; nothing new is assumed.
        let over_inputs = entry_snapshot_conjuncts(
            proposition,
            &mut storage.at_entry_over_shared_inputs(references, tables),
        )
        .map_err(|unbound| unbound.refusal(id, Construct::Machine))?;
        for stated in over_inputs {
            if !premises.contains(&stated) {
                premises.push(stated);
            }
        }
        for stated in premises {
            push_knowledge(
                tables,
                stated,
                ProgramPoint::BlockEntry(lowered.entry),
                Justification::EntryRequirement {
                    clause: position(clause, id)?,
                },
            );
        }
    }
    let sites = call_contracts::MachineCalls::new(lowered, tables)?;
    for invocation in tables.invocations.keys().collect::<Vec<_>>() {
        let row = terminal_check_tables::row(
            &tables.invocations,
            invocation,
            id,
            Construct::Invocation(invocation),
        )?;
        if let InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } = row.site
        {
            let call = sites.invocation(module, lowered, tables, row)?;
            let formals = call.structural_inputs();
            let ensures = call.contract.ensures.scalar_clauses();
            let mut inputs = storage.at_cleanup_call(
                references,
                tables,
                &row.actuals,
                formals,
                edge,
                action_ordinal,
                Construct::Invocation(invocation),
            )?;
            // Cleanup is Unit and its actual is Owned. As for an ordinary
            // owned input, guarantees denote the captured invocation inputs.
            let mut propositions = Vec::new();
            for (position, clause) in ensures {
                if let Some(bound) = returned_guarantee(clause, &mut inputs)
                    .map_err(|unbound| unbound.refusal(id, Construct::Invocation(invocation)))?
                {
                    propositions.push((position, bound));
                }
            }
            for (clause, proposition) in propositions {
                push_knowledge(
                    tables,
                    proposition,
                    ProgramPoint::AfterCleanup {
                        edge,
                        action_ordinal,
                    },
                    Justification::CalleeGuarantee {
                        invocation,
                        clause: position(clause, id)?,
                    },
                );
            }
            continue;
        }
        // A call with no normal completion is a terminator. Its callee's
        // guarantees "apply only on normal return; external exit neither
        // establishes them nor necessarily violates them"
        // (calls_and_outcomes.md), and it has no return, so it adds no
        // knowledge.
        let operation = match row.site {
            InvocationSite::Operation(operation) => operation,
            InvocationSite::InvokeNoNormal(_)
            | InvocationSite::ExternalCompletion(_)
            | InvocationSite::Cleanup { .. } => continue,
        };
        let call = sites.invocation(module, lowered, tables, row)?;
        let contract = &call.contract;
        let erased = erased_actuals(contract, call.inputs, id, invocation)?;
        // What this call returns as the selected operation a clause of
        // this machine names (`AppliedOperation`).
        let applied = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => tables
                .applied_operations
                .iter()
                .filter(|applied| {
                    applied.callee == callee && applied.site.is_none_or(|site| site == row.site)
                })
                .map(|applied| applied.statement.clone())
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        };
        // What a sibling member of this machine's implementation ensures of
        // itself (`RealizedGuarantee`).
        let realized = match row.callee {
            Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => tables
                .realized_guarantees
                .iter()
                .filter(|realized| realized.callee == callee)
                .map(|realized| (realized.clause, realized.statement.clone()))
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        };
        let mut ensures = contract.ensures.scalar_clauses().peekable();
        if ensures.peek().is_none() && applied.is_empty() && realized.is_empty() {
            continue;
        }
        let mut returned = storage.after_call(
            references,
            tables,
            &row.actuals,
            &call,
            operation,
            Construct::Invocation(invocation),
        )?;
        // Resolve each guarantee against this invocation's retained inputs and
        // returned storage before mutating the caller's knowledge table.
        let mut propositions = Vec::new();
        for (position, clause) in ensures {
            if let Some(bound) = returned_guarantee(
                clause,
                &mut ErasedTerms {
                    terms: &erased,
                    runtime: &mut returned,
                },
            )
            .map_err(|unbound| unbound.refusal(id, Construct::Invocation(invocation)))?
            {
                propositions.push((position, bound));
            }
        }
        // An argument the statement cannot name leaves the call opaque.
        let applied = applied
            .iter()
            .filter_map(|statement| {
                substitute(
                    statement,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut returned,
                    },
                )
                .ok()
            })
            .collect::<Vec<_>>();
        // A clause the call's actuals cannot name leaves it unused.
        let realized = realized
            .iter()
            .filter_map(|(clause, statement)| {
                substitute(
                    statement,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut returned,
                    },
                )
                .ok()
                .map(|proposition| (*clause, proposition))
            })
            .collect::<Vec<_>>();
        for (clause, proposition) in propositions {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::AfterOperation(operation),
                Justification::CalleeGuarantee {
                    invocation,
                    clause: position(clause, id)?,
                },
            );
        }
        for proposition in applied {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::AfterOperation(operation),
                Justification::CallCongruence { invocation },
            );
        }
        for (clause, proposition) in realized {
            push_knowledge(
                tables,
                proposition,
                ProgramPoint::AfterOperation(operation),
                Justification::RealizationGuarantee { invocation, clause },
            );
        }
    }

    Ok(())
}

/// What one module's machine checks share: the module's analyses (its
/// descriptor rows, type index and borrowed-storage summaries) and the
/// callee summaries of graphs the analyses do not share, so each callee is
/// replayed once per module rather than once per checked caller. Each
/// summary table serves graphs built one way, and a summary from one does
/// not describe another's rows.
pub(crate) struct ModuleReplays<'r, 'm> {
    /// Built from the module every table here was built from. A check of
    /// any other module, even an equal copy, builds its own.
    analyses: &'r terminal_semantics::ModuleAnalyses<'m>,
    /// For each machine check's own borrowed-storage graph when the module's
    /// nominal calls or scoped requirement addresses make the analyses' rows
    /// the wrong ones (`places::reference_graph_with_generic_calls`).
    borrowed_storage: terminal_semantics::descriptor_results::ModuleSummaries<'r>,
    /// The module's cleanup machines and types by identity, or why they
    /// have none; `minted` refuses each machine with that reason.
    cleanup_catalog: Result<owned_cleanup::Catalog<'r>, &'static str>,
    /// What the affine check received for each machine's claim walk, sorted
    /// by machine; empty when no affine check ran on this module.
    received_claims: &'r [(MachineId, minted::ReceivedClaims)],
}

impl<'r, 'm> ModuleReplays<'r, 'm> {
    fn built_from(&self, module: &TerminalModule) -> bool {
        std::ptr::eq(self.analyses.module(), module)
    }

    /// The module's analyses, when these replays were built from `module`.
    pub(crate) fn analyses(
        &self,
        module: &TerminalModule,
    ) -> Option<&'r terminal_semantics::ModuleAnalyses<'m>> {
        self.built_from(module).then_some(self.analyses)
    }

    /// The cleanup catalog, when these replays were built from `module`.
    pub(crate) fn cleanup_catalog(
        &self,
        module: &TerminalModule,
    ) -> Option<&Result<owned_cleanup::Catalog<'r>, &'static str>> {
        self.built_from(module).then_some(&self.cleanup_catalog)
    }

    /// What the affine check received for `machine`'s claim walk over
    /// `module`, when it ran on that exact module.
    pub(crate) fn received_claims(
        &self,
        module: &TerminalModule,
        machine: MachineId,
    ) -> Option<&minted::ReceivedClaims> {
        if !self.built_from(module) {
            return None;
        }
        let claims = self.received_claims;
        claims
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map(|position| &claims[position].1)
    }
}

/// What deciding one machine's obligations needs: value types, dominance,
/// and the proposition context; filling the knowledge table on the way.
/// Inference publishes contracts and proof rows. The control-flow edges,
/// value declarations and structural places are fixed when lowering finishes.
pub(crate) struct MachineStructure {
    rankings: Checked<rankings::Plan>,
    join_plan: joins::JoinPlan,
    pub(crate) types: IdTable<ValueId, ScalarType>,
    pub(crate) graph: Graph,
    pub(crate) context: PropositionContext,
    storage_boundaries: Checked<std::sync::Arc<places::StorageBoundaries>>,
}

/// Storage and scalar facts can depend on the current contracts of other
/// machines. Reuse them only while the module has the same contracts.
struct MachineProofInputs {
    storage: std::sync::Arc<places::StoragePlan>,
    facts: terminal_check_tables::MachineKnowledge,
    propositions: terminal_check_tables::MachinePropositions,
}

struct FormedMachine {
    structure: std::sync::Arc<MachineStructure>,
    inputs: std::sync::OnceLock<MachineProofInputs>,
}

type MachineStructures = IdTable<MachineId, Checked<FormedMachine>>;

impl MachineStructure {
    fn new(
        lowered: &TerminalMachine,
        tables: &MachineTables,
        declarations: &[terminal_psi::StructuralTypeDeclaration],
    ) -> Checked<Self> {
        let id = lowered.id;
        let types = tables.values.map(|_, row| row.scalar_type);
        let graph = Graph::new(id, lowered, tables)?;
        // A value of a type parameter has no type the kernel could hold it at,
        // so the context does not list it (`concrete`). The machine's own places
        // are listed so a goal may name one: a byte predicate of an input view
        // (`Storage::byte_source`) stays a term over that input's place.
        let context = PropositionContext::from_value_types_and_places(
            types
                .iter()
                .filter(|(value, _)| {
                    tables
                        .values
                        .get(*value)
                        .is_none_or(|row| row.rigid.is_none())
                })
                .map(|(value, scalar_type)| (value, *scalar_type)),
            lowered
                .structural_places
                .iter()
                .map(|place| (place.id, place.kind)),
        )
        .map_err(|_| {
            refusal(
                RefusalReason::Unsupported,
                id,
                Construct::Machine,
                "value types do not form a proposition context",
            )
        })?;
        Ok(Self {
            rankings: rankings::form(lowered, tables, &graph, declarations),
            join_plan: joins::JoinPlan::form(lowered, tables, &graph)?,
            storage_boundaries: places::StorageBoundaries::form(id, lowered, tables, &graph),
            types,
            graph,
            context,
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
    structure: std::sync::Arc<MachineStructure>,
    /// The machine's borrowed-storage closure; shared rows borrow the
    /// module's analyses.
    reference_graph: terminal_semantics::DescriptorRows<'r>,
    ranking_bindings: std::sync::Arc<rankings::Bindings>,
}

/// The checking continuation borrows the same descriptor and storage analysis
/// that admitted rankings and filled knowledge. It cannot outlive preparation.
struct PreparedMachine<'scope, 'analysis> {
    formed_body_facts: bool,
    join_plan: &'scope joins::JoinPlan,
    module: &'analysis TerminalModule,
    lowered: &'analysis TerminalMachine,
    id: MachineId,
    types: &'scope IdTable<ValueId, ScalarType>,
    graph: &'scope Graph,
    context: &'scope PropositionContext,
    ranking_bindings: &'scope rankings::Bindings,
    normal_guarantees: &'scope minted::NormalGuarantees,
    storage: &'scope places::Storage<'analysis>,
    references: &'scope mut terminal_semantics::descriptor_results::DescriptorAnalysis<'analysis>,
}

impl PreparedMachine<'_, '_> {
    /// Decides every arrival of this machine's joins into `decided`
    /// (`joins::check`) and returns the weakened joins.
    fn check_joins(
        &mut self,
        tables: &mut MachineTables,
        decided: Option<&mut [Option<Checked<Discharged>>]>,
        counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
        unreached: &[ValueId],
        law_instances: equality::LawScope<'_>,
        activity: &mut ProofSearchActivity,
    ) -> Checked<Vec<BlockId>> {
        joins::check(
            &joins::Machine {
                formed_body_facts: self.formed_body_facts,
                plan: self.join_plan,
                module: self.module,
                lowered: self.lowered,
                storage: self.storage,
                id: self.id,
                types: self.types,
                graph: self.graph,
                context: self.context,
                ranking_bindings: self.ranking_bindings,
                unreached,
                law_instances,
            },
            tables,
            decided,
            counterexamples,
            activity,
            self.references,
        )
    }

    /// A replay on a copy of the machine's tables needs the knowledge its
    /// joins admit, not their verdicts. Returns the values the integer rules
    /// do not reach in that copy (`Unreached`).
    fn replay_joins(
        &mut self,
        tables: &mut MachineTables,
        unreached: &Unreached,
        activity: &mut ProofSearchActivity,
    ) -> Checked<Vec<ValueId>> {
        let beyond = unreached.values(self.lowered, tables);
        if !self.join_plan.has_work()
            && !self
                .module
                .proofs
                .scalar_block_invariants
                .iter()
                .any(|row| row.machine == self.id)
        {
            return Ok(beyond);
        }
        self.check_joins(
            tables,
            None,
            None,
            &beyond,
            equality::LawScope {
                instances: &[],
                identities: None,
            },
            activity,
        )?;
        Ok(beyond)
    }
}

impl Prepared<'_> {
    #[cfg_attr(not(any(test, feature = "test-support")), allow(dead_code))]
    fn references<'a>(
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
        id,
        tables,
        &inhabitation,
        minted::ClaimRows::Alone,
        |_, _| Ok(()),
    )
    .map(|(prepared, ())| prepared)
}

fn prepare_inhabitation(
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
type InferenceAnalyses<'a> = Result<
    terminal_semantics::ModuleAnalyses<'a>,
    terminal_semantics::descriptor_results::DescriptorGraphError,
>;

fn with_prepared_machine<'r, 'module: 'r, Outcome>(
    formed: formation::FormedModule<'module>,
    inference_analyses: Option<&'r InferenceAnalyses<'module>>,
    id: MachineId,
    tables: &mut MachineTables,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    rows: minted::ClaimRows<'_, 'r, '_>,
    check: impl FnOnce(PreparedMachine<'_, '_>, &mut MachineTables) -> Checked<Outcome>,
) -> Checked<(Prepared<'r>, Outcome)> {
    let summaries = rows.replays();
    let module = formed.source();
    let machines = &module.machines;
    let lowered = terminal_machine(machines, id, id)?;
    let fill = tables.knowledge.is_empty();
    let local_inputs = std::sync::OnceLock::new();
    let (structure, inputs) = match formed.structures {
        Some(rows) => {
            let machine = terminal_check_tables::row(rows, id, id, Construct::Machine)?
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
    };
    let MachineStructure {
        rankings,
        join_plan,
        types,
        graph,
        context,
        storage_boundaries,
    } = structure.as_ref();
    // Before anything is decided: the rows must be the ones the lowered form
    // owes, at its points, or deciding every row proves nothing (`minted`).
    // A consumer re-checking a saved proof decides rows too, so it checks
    // them the same way.
    let normal_guarantees =
        minted::follow_the_lowered_form(id, formed, lowered, tables, types, inhabitation, rows)?;
    theorems::validate(module, lowered, tables, graph)?;
    // A machine check of the module the replays were built from reads the
    // module's analyses. Inference checks a module it is still editing, so
    // it builds this machine's closure and type index alone.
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
    let (ranking_bindings, result) = {
        let independent;
        let kind = terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage;
        let (mut references, type_index) = match shared {
            Some((analyses, summaries)) => {
                let mut references = analyses.analysis(kind, &reference_graph);
                if let terminal_semantics::DescriptorRows::Owned(_) = &reference_graph {
                    references.share_summaries(&summaries.borrowed_storage, formed.nominal_calls());
                }
                (references, analyses.types())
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
                        RefusalReason::Unsupported,
                        id,
                        Construct::Machine,
                        &error.in_module(module),
                    )
                })?;
                (analyses.analysis(kind, &reference_graph), analyses.types())
            }
        };
        let mut storage = match inputs.get() {
            Some(input) => places::Storage::for_plan(
                id,
                lowered,
                module,
                formed.nominal_calls(),
                graph,
                type_index,
                input.storage.clone(),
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
                &mut references,
                storage_boundaries.clone()?,
            )?,
        };
        storage.formed = Some(formed);
        // Form the body facts during the first real check. The descriptor
        // analysis and storage are already live here, including for a witness.
        // Requirements with no body never request these facts.
        if formed.structures.is_some() && inputs.get().is_none() {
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
        // domains.md: "Mutation invalidates subject-bound facts unless
        // preserved or re-established." A routed domain is re-established
        // only by a machine its declaration names, so any other machine
        // that changes part of such a value cannot keep the domain on it.
        if let Some((operation, domain)) = storage.unauthorized_routed_write() {
            return Err(refusal(
                RefusalReason::Violation,
                id,
                Construct::Operation(operation),
                &format!(
                    "this statement changes, or lends for change, part of a value that carries \
                     {} in a machine that is not one of the domain's establishment routes: only \
                     a machine the domain's declaration names may change such a value and keep \
                     the domain on it",
                    formed.domain_label(domain),
                ),
            ));
        }
        let ranking_bindings = rankings
            .as_ref()
            .map_err(Clone::clone)?
            .admit(&storage, &mut references)?;
        if fill {
            storage.owed_are_minted(tables)?;
            match inputs.get() {
                Some(input) => {
                    tables.knowledge.clone_from(&input.facts);
                    tables.propositions.clone_from(&input.propositions);
                }
                None => form_body_facts(
                    module,
                    id,
                    lowered,
                    tables,
                    types,
                    (&storage, &mut references),
                )?,
            }
            fill_contract_facts(module, id, lowered, tables, (&storage, &mut references))?;
        }

        let result = check(
            PreparedMachine {
                formed_body_facts: fill && inputs.get().is_some() && formed.structures.is_some(),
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
    ))
}

/// A published `ensures` clause holds when every `Destination::Return` edge
/// has a certificate-discharged `NormalGuarantee` for it naming this
/// published identity; vacuously when there is no return edge.
/// control_flow.md: "All normal returns, including returns after a cycle,
/// must establish the published guarantees."
fn published(
    tables: &MachineTables,
    guarantees: &minted::NormalGuarantees,
    id: MachineId,
    published: ObligationId,
    clause: u32,
    decided: &[Option<Checked<Discharged>>],
) -> Checked<Discharged> {
    let unproved = |detail: &str| {
        refusal(
            RefusalReason::Unproved(UnprovedCause::ReturnDoesNotEstablish),
            id,
            Construct::Obligation(published),
            detail,
        )
    };
    let mut exits = Vec::new();
    for (edge, row) in tables.edges.iter() {
        if row.destination != Destination::Return {
            continue;
        }
        let Some(obligation) = guarantees.get(edge, clause, published) else {
            return Err(unproved(
                "a normal return owes no guarantee for this clause",
            ));
        };
        let position = usize::try_from(obligation.get() - 1).unwrap_or(usize::MAX);
        match decided.get(position) {
            Some(Some(Ok(
                Discharged::Certificate(_)
                | Discharged::Identity(_)
                | Discharged::Identities(_)
                | Discharged::Law(_)
                | Discharged::ConservedContent(_),
            ))) => exits.push(obligation),
            _ => return Err(unproved("a normal return does not establish this clause")),
        }
    }
    Ok(Discharged::EveryExit(exits))
}

fn push_knowledge(
    tables: &mut MachineTables,
    proposition: Proposition,
    available_from: ProgramPoint,
    justification: Justification,
) {
    let proposition = tables.propositions.intern(proposition);
    tables.knowledge.push(KnowledgeRow {
        proposition,
        available_from,
        justification,
        premises: Vec::new(),
    });
}

/// The proposition a knowledge row states.
fn knowledge_proposition(tables: &MachineTables, row: KnowledgeId) -> Option<Proposition> {
    let row = tables.knowledge.get(row)?;
    tables.propositions.get(row.proposition)
}

fn position(index: usize, machine: MachineId) -> Checked<u32> {
    u32::try_from(index).map_err(|_| {
        refusal(
            RefusalReason::Unsupported,
            machine,
            Construct::Machine,
            "clause position exceeds u32",
        )
    })
}

fn semantics_refusal(
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
) -> impl Fn(terminal_semantics::OperationSemanticError) -> Refusal {
    move |error| Refusal {
        reason: RefusalReason::Unsupported,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Operation(operation)),
        source_span: None,
        detail: format!("operation semantics {error:?}"),
        obligation: None,
    }
}

/// The equation an operation establishes on its normal successor, as
/// Terminal semantics states it, or `None` for an operation with none (a
/// call).
fn result_equation(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    operation: &terminal_psi::Operation,
    types: &IdTable<ValueId, ScalarType>,
) -> Checked<Option<Proposition>> {
    let machine = lowered.id;
    let malformed = |reason| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Operation(operation.id),
            reason,
        )
    };
    if let Some(fact) = terminal_semantics::storage_alignment_fact(
        &module.types.structural_types,
        lowered,
        operation,
    )
    .map_err(malformed)?
    {
        return Ok(Some(fact));
    }
    if let Some(equation) = terminal_semantics::scalar_application_read_equation(
        &module.scalars.scalar_applications,
        operation,
    )
    .map_err(malformed)?
    {
        return Ok(Some(equation));
    }
    let refuse = semantics_refusal(machine, operation.id);
    if let Some(semantics) =
        terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
            .map_err(&refuse)?
    {
        return Ok(Some(semantics.result_equation().clone()));
    }
    // A Trapping operation's normal successor is reached only where it did
    // not trap, and there it computed the Exact primitive's result.
    if let Some(semantics) =
        terminal_semantics::trapping_integer_semantics(operation, types).map_err(&refuse)?
    {
        return Ok(Some(semantics.result_equation().clone()));
    }
    Ok(
        terminal_semantics::goal_free_scalar_leaf_semantics(operation, types)
            .map_err(&refuse)?
            .map(|semantics| semantics.result_equation().clone()),
    )
}

/// A call's scalar lane: the actuals a callee clause's formals stand for.
/// Elaboration numbers a machine's scalar formals apart from its record
/// formals (the `k`-th scalar formal is its value `k + 1`), so a clause term
/// is replaced by position in this lane. A record actual is a place and has
/// no value identity: a clause names a field of it, which stands for what
/// that field of the actual holds at the call (`places`, `AtCall`).
pub(crate) fn scalar_actuals(actuals: &[Actual]) -> Vec<ValueId> {
    let mut scalars = Vec::with_capacity(actuals.len());
    for actual in actuals {
        match actual {
            Actual::Value(value) => scalars.push(*value),
            Actual::Place(_) => {}
        }
    }
    scalars
}

/// Why a clause could not be stated over this machine's values.
pub(crate) enum Unbound {
    /// The clause has a form or names something this route does not serve.
    Unsupported(&'static str),
    /// A name of the clause stands for nothing with a value identity where
    /// the clause is used, so the clause cannot be proved there.
    Unproved(&'static str),
    /// Resolving a name refused.
    Refused(Refusal),
}

impl Unbound {
    fn refusal(self, machine: MachineId, concerns: Construct) -> Refusal {
        match self {
            Self::Unsupported(detail) => {
                refusal(RefusalReason::Unsupported, machine, concerns, detail)
            }
            // The clause cannot be stated over values here, so no derivation
            // of it exists from what this point knows.
            Self::Unproved(detail) => refusal(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                machine,
                concerns,
                detail,
            ),
            Self::Refused(refusal) => refusal,
        }
    }
}

use terminal_semantics::substitution::clauses::substitute_sufficient_clause;
pub(crate) use terminal_semantics::substitution::clauses::{
    CaseAnswer, ClauseBindings as Bindings, substitute_clause as substitute,
    substitute_clause_term as bound,
};

/// A callee must prove every guarantee. A caller can use a guarantee as
/// knowledge only when its post-call storage gives every term an identity.
fn returned_guarantee(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Option<Proposition>, Unbound> {
    match substitute(clause, bindings) {
        Ok(proposition) => Ok(Some(proposition)),
        Err(Unbound::Unproved(_)) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Express a machine input contract in the same vocabulary when assuming it
/// at entry and when proving it is forwarded intact. An observable field has
/// an SSA identity. An unread field still names its original entry snapshot.
pub(crate) fn entry_snapshot_conjuncts(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Vec<Proposition>, Unbound> {
    storage_conjuncts(clause, bindings, |unread| Some(unread.clone()))
}

/// States one of this machine's own entry clauses as a goal over its entry
/// storage. An atomic part the entry binding cannot state
/// (`Unbound::Unproved`: an element no operation reads at entry) keeps its
/// form over the machine's own formals, the form `entry_snapshot_conjuncts`
/// gives the same part of a `requires` premise and a call gives a shared
/// input it reads. The goal then names the same unread entry observation as
/// the premises about it, and nothing else proves it.
pub(crate) fn entry_goal(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Proposition, Unbound> {
    let parts = |parts: &[Proposition], bindings: &mut dyn Bindings<Error = Unbound>| {
        parts
            .iter()
            .map(|part| entry_goal(part, bindings))
            .collect::<Result<Vec<_>, _>>()
    };
    match clause {
        Proposition::Conjunction(conjuncts) => {
            Ok(Proposition::Conjunction(parts(conjuncts, bindings)?))
        }
        Proposition::Disjunction(disjuncts) => {
            Ok(Proposition::Disjunction(parts(disjuncts, bindings)?))
        }
        part => match substitute_goal(part, bindings) {
            Err(Unbound::Unproved(_)) => Ok(part.clone()),
            stated => stated,
        },
    }
}

/// A conjunction admits independent projections. A disjunction must remain
/// whole even if only one of its alternatives mentions an unread field.
fn storage_conjuncts(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
    unobserved: fn(&Proposition) -> Option<Proposition>,
) -> Result<Vec<Proposition>, Unbound> {
    let mut pending = vec![clause];
    let mut stated = Vec::new();
    while let Some(part) = pending.pop() {
        if let Proposition::Conjunction(parts) = part {
            pending.extend(parts);
            continue;
        }
        match substitute(part, bindings) {
            Ok(part) => stated.push(part),
            Err(Unbound::Unproved(_)) => stated.extend(unobserved(part)),
            Err(error) => return Err(error),
        }
    }
    Ok(stated)
}

/// States a clause the checker must prove: a goal, never a premise.
///
/// A disjunct this point cannot state over its values counts as false, and
/// the rest of the disjunction must hold. Proving the remaining disjuncts
/// proves the whole clause, because each disjunct only adds ways for it to
/// hold. An inferred input condition (`entry_inputs`) needs this: it joins
/// what each caller establishes, so one caller's disjunct can name a field
/// that another caller never reads and so has no value for.
///
/// Only `Unbound::Unproved` parts are dropped. A clause form this route does
/// not serve, or a refused name, still refuses.
pub(crate) fn substitute_goal(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Proposition, Unbound> {
    // A single reaching alternative may decide the whole disjunction. Keep
    // that correlation before trying the branches this arrival can observe.
    match substitute_sufficient_clause(clause, bindings) {
        Err(Unbound::Unproved(_))
            if matches!(
                clause,
                Proposition::Conjunction(_) | Proposition::Disjunction(_)
            ) =>
        {
            from_observed_parts(clause, bindings, Observation::Goal)
        }
        // An erased actual can make a previously scalar equality mention
        // a declaration application. Use the same typed form as authored
        // clause applications, and keep the ordinary scalar route otherwise.
        Ok(Proposition::Equal(left, right))
            if [&left, &right]
                .into_iter()
                .any(|term| matches!(term, ScalarTerm::DeclarationApplication { .. })) =>
        {
            terminal_codec::contract_forms::equal(left, right)
                .map_err(|_| Unbound::Unsupported("an erased equality has no canonical form"))
        }
        result => result,
    }
}

/// A read may name one leaf of a value whose type constrains several.
/// Observing fewer conjuncts weakens a premise. Each still follows from
/// the original clause; every alternative of a disjunction remains necessary.
pub(crate) fn substitute_observed_premise(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
) -> Result<Proposition, Unbound> {
    match substitute(clause, bindings) {
        Err(Unbound::Unproved(_))
            if matches!(
                clause,
                Proposition::Conjunction(_) | Proposition::Disjunction(_)
            ) =>
        {
            from_observed_parts(clause, bindings, Observation::Premise)
        }
        result => result,
    }
}

#[derive(Clone, Copy)]
enum Observation {
    Goal,
    Premise,
}

fn from_observed_parts(
    clause: &Proposition,
    bindings: &mut dyn Bindings<Error = Unbound>,
    observation: Observation,
) -> Result<Proposition, Unbound> {
    let (parts, conjunction) = match clause {
        Proposition::Conjunction(parts) => (parts, true),
        Proposition::Disjunction(parts) => (parts, false),
        _ => {
            return match observation {
                Observation::Goal => substitute_sufficient_clause(clause, bindings),
                Observation::Premise => substitute(clause, bindings),
            };
        }
    };
    let (deciding, unit) = if conjunction {
        (Proposition::Falsehood, Proposition::Truth)
    } else {
        (Proposition::Truth, Proposition::Falsehood)
    };
    let mut kept = Vec::with_capacity(parts.len());
    let mut unstated = None;
    for part in parts {
        match from_observed_parts(part, bindings, observation) {
            Ok(part) if part == deciding => return Ok(deciding),
            Ok(part) if part == unit => {}
            Ok(part) => kept.push(part),
            Err(Unbound::Unproved(detail)) => {
                unstated = unstated.or(Some(Unbound::Unproved(detail)))
            }
            Err(unbound) => return Err(unbound),
        }
    }
    if let Some(unbound) = unstated
        && (matches!(observation, Observation::Goal) == conjunction || kept.is_empty())
    {
        return Err(unbound);
    }
    Ok(match kept.len() {
        0 => unit,
        1 => kept.remove(0),
        _ if conjunction => Proposition::Conjunction(kept),
        _ => Proposition::Disjunction(kept),
    })
}

impl From<&'static str> for Unbound {
    fn from(detail: &'static str) -> Self {
        Self::Unsupported(detail)
    }
}

/// A call's erased lane: each `[erased]` scalar formal of the callee with the
/// term the call supplies for it. `wiki/spec/proofs/contracts.md`, "Explicit
/// erased bindings": "Construction supplies the erased term". The check
/// tables hold no row for such an actual, because it is a term and not a
/// value or a place, so it is read from the call in the lowered form, where
/// Terminal Psi keeps it (`erased_arguments`). A term names values of the
/// caller or literals; any other form is refused, as in `substitute`.
fn erased_actuals(
    contract: &call_contracts::PublicContract<'_>,
    inputs: call_contracts::Inputs<'_>,
    id: MachineId,
    invocation: terminal_check_tables::InvocationId,
) -> Checked<Vec<(ValueId, ScalarTerm)>> {
    let refuse = |reason, detail| refusal(reason, id, Construct::Invocation(invocation), detail);
    if contract.erased_proof_formals.len() != inputs.erased_proof_arguments.len()
        || contract.erased_proof_formals.iter().any(|formal| {
            !matches!(
                formal.source,
                terminal_psi::ProofFormalSource::GenericParameter(_)
            )
        })
        || inputs.erased_proof_arguments.iter().any(|actual| {
            !matches!(
                actual,
                semantic_vocabulary::ProofTerm::Mathematical { .. }
                    | semantic_vocabulary::ProofTerm::InvocationFormal { .. }
            )
        })
    {
        return Err(refuse(
            RefusalReason::Unsupported,
            "callee lost its exact checked theorem supply",
        ));
    }
    let supplied = inputs.erased_arguments;
    if supplied.len() != contract.erased_scalar_formals.len() {
        return Err(refuse(
            RefusalReason::ForeignIdentity,
            "call supplies another number of erased terms than its callee declares",
        ));
    }
    contract
        .erased_scalar_formals
        .iter()
        .zip(supplied)
        .map(|(formal, term)| match term {
            ScalarTerm::Value { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::DeclarationApplication { .. } => Ok((formal.id, term.clone())),
            _ => Err(refuse(
                RefusalReason::Unsupported,
                "erased actual outside values, literals, and declaration applications",
            )),
        })
        .collect()
}

/// A call's erased terms standing for the callee's `[erased]` scalar
/// formals, over the bindings of its runtime formals. An erased formal's
/// identity follows the callee's result pseudo-value
/// (`Signature::formal_values`), so it never collides with a runtime formal;
/// every other name is the runtime bindings' to resolve.
pub(crate) struct ErasedTerms<'a> {
    pub(crate) terms: &'a [(ValueId, ScalarTerm)],
    pub(crate) runtime: &'a mut dyn Bindings<Error = Unbound>,
}

impl Bindings for ErasedTerms<'_> {
    type Error = Unbound;
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Unbound> {
        self.runtime.whole_input(root)
    }
    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Unbound> {
        self.runtime.identity_input(subject)
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.runtime.validate_float_meaning_source(source)
    }

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        let Some((_, supplied)) = self.terms.iter().find(|(formal, _)| *formal == id) else {
            return self.runtime.value(id, scalar_type);
        };
        if supplied.scalar_type() != scalar_type {
            return Err(Unbound::Unsupported(
                "erased actual type differs from the formal's",
            ));
        }
        Ok(supplied.clone())
    }

    fn value_alternatives(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Unbound> {
        if self.terms.iter().any(|(formal, _)| *formal == id) {
            self.value(id, scalar_type).map(|value| vec![value])
        } else {
            self.runtime.value_alternatives(id, scalar_type)
        }
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.field(version, root, path, scalar_type)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.structural_read(root, path, scalar_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Unbound> {
        self.runtime
            .field_alternatives(version, root, path, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.extent(root, path, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.byte_predicate(predicate, root, path)
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        self.runtime.case(root, path, case)
    }
}

/// The caller's scalar actual a callee's scalar formal stands for.
pub(crate) fn scalar_actual(
    actuals: &[ValueId],
    tables: &MachineTables,
    id: ValueId,
    scalar_type: ScalarType,
) -> Result<ScalarTerm, Unbound> {
    let actual = usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| actuals.get(position))
        .ok_or(Unbound::Unsupported(
            "clause names a value that is not a formal",
        ))?;
    let row = tables.values.get(*actual).ok_or(Unbound::Unsupported(
        "actual is past the end of the caller's values",
    ))?;
    if row.scalar_type != scalar_type {
        return Err(Unbound::Unsupported(
            "actual type differs from the formal's",
        ));
    }
    Ok(ScalarTerm::value(*actual, scalar_type))
}

/// States one of a callee's entry clauses (a `requires` or a published crash
/// route) over one call with `state`. A scalar formal is the scalar actual in
/// its lane, an `[erased]` formal is the term the call supplies, and a field
/// or element of a record formal is what that storage of the record actual
/// holds when the call is made (calls_and_outcomes.md: "Declared
/// requirements and published crash routes describe invocation entry").
pub(crate) fn at_call_actuals<'a>(
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    tables: &MachineTables,
    (invocation, row, call): (
        terminal_check_tables::InvocationId,
        &terminal_check_tables::edges::InvocationRow,
        &call_contracts::Invocation<'_>,
    ),
    id: MachineId,
    concerns: Construct,
    state: impl FnOnce(&mut dyn Bindings<Error = Unbound>) -> Result<Proposition, Unbound>,
) -> Checked<Proposition> {
    let erased = erased_actuals(&call.contract, call.inputs, id, invocation)?;
    let formals = call.structural_inputs();
    let over_actuals = |runtime: &mut dyn Bindings<Error = Unbound>| {
        state(&mut ErasedTerms {
            terms: &erased,
            runtime,
        })
    };
    match row.site {
        InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => over_actuals(&mut storage.at_cleanup_call(
            references,
            tables,
            &row.actuals,
            formals,
            edge,
            action_ordinal,
            concerns,
        )?),
        site => over_actuals(&mut storage.at_call(
            references,
            tables,
            &row.actuals,
            formals,
            site,
            concerns,
        )?),
    }
    .map_err(|unbound| unbound.refusal(id, concerns))
}

/// The goal of one obligation, over this machine's values.
#[allow(clippy::too_many_arguments)]
fn goal<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    id: MachineId,
    obligation: ObligationId,
    kind: &ObligationKind,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    ranking_bindings: &rankings::Bindings,
) -> Checked<Proposition> {
    let goal = stated_goal(
        module,
        lowered,
        (storage, references),
        id,
        obligation,
        kind,
        tables,
        types,
        ranking_bindings,
    )?;
    concrete(tables, id, Construct::Obligation(obligation), &goal)?;
    Ok(goal)
}

fn unproved_conservation(machine: MachineId, obligation: ObligationId, detail: &str) -> Refusal {
    refusal(
        RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
        machine,
        Construct::Obligation(obligation),
        detail,
    )
}

/// Refuses a proposition that names a value of a type parameter.
///
/// A generic check form declares such a value with a stand-in type
/// (`RigidType::DECLARED_AS`), because the lowered form has no other way to
/// declare one. Nothing may be proved about it from that declaration, and no
/// proof rule is yet marked as holding at every type, so a goal or a
/// hypothesis over such a value is refused as outside the route: every goal
/// passes here from `goal`, and every hypothesis from `hypotheses`.
fn concrete(
    tables: &MachineTables,
    id: MachineId,
    concerns: Construct,
    proposition: &Proposition,
) -> Checked<()> {
    let rigid = proposition.any_value_id(|value| {
        tables
            .values
            .get(value)
            .is_some_and(|row| row.rigid.is_some())
    });
    if rigid {
        return Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "a proposition names a value of a type parameter",
        ));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn stated_goal<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    id: MachineId,
    obligation: ObligationId,
    kind: &ObligationKind,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    ranking_bindings: &rankings::Bindings,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    match *kind {
        ObligationKind::IntegerWidthPositive { parameter } => {
            let integer = semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is a supported carrier");
            Ok(Proposition::LessThan(
                ScalarTerm::integer(integer, semantic_vocabulary::IntegerValue::Unsigned(0))
                    .expect("zero is a u64 value"),
                ScalarTerm::value(parameter, ScalarType::Integer(integer)),
            ))
        }
        ObligationKind::OperationSafety { site } => storage.safety_goal(site, obligation, types),
        ObligationKind::TheoremRequirement { edge, clause } => theorems::goal(
            module,
            id,
            (storage, &mut *references),
            tables,
            edge,
            clause,
        ),
        ObligationKind::CallRequirement { invocation, clause } => {
            let row = terminal_check_tables::row(
                &tables.invocations,
                invocation,
                id,
                Construct::Invocation(invocation),
            )?;
            let call = call_contracts::invocation(module, lowered, tables, invocation, row)?;
            let clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| call.contract.requires.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "callee has no such requires clause",
                    )
                })?;
            at_call_actuals(
                (storage, references),
                tables,
                (invocation, row, &call),
                id,
                concerns,
                |bindings| substitute_goal(clause, bindings),
            )
        }
        ObligationKind::DataDomain { operation, clause } => {
            storage.domain_goal(references, tables, operation, clause, concerns)
        }
        ObligationKind::NormalGuarantee { exit, clause, .. } => {
            let clause = usize::try_from(clause)
                .ok()
                .and_then(|clause| lowered.contract.ensures.get(clause))
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "machine has no such ensures clause",
                    )
                })?;
            substitute_goal(
                &clause.proposition,
                &mut storage.at_return(references, tables, exit, concerns)?,
            )
            .map_err(|unbound| unbound.refusal(id, concerns))
        }
        ObligationKind::PublishedGuarantee { .. } => Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "a published clause is decided from its exits, not proved",
        )),
        ObligationKind::ArrivalInvariant { edge } => joins::arrival_goal(
            lowered,
            id,
            obligation,
            edge,
            tables,
            storage,
            &module.proofs.scalar_block_invariants,
            references,
        ),
        ObligationKind::CrashCoverage { site, cause } => crashes::coverage_goal(
            module,
            lowered,
            (storage, references),
            tables,
            types,
            id,
            obligation,
            site,
            cause,
        ),
        ObligationKind::RankComparison { component, edge } => rankings::goal(
            lowered,
            ranking_bindings,
            obligation,
            component,
            edge,
            rankings::Comparison::Claimed,
        ),
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. }
        | ObligationKind::ExecutableMembership { .. }
        | ObligationKind::WellFoundedness { .. } => Err(refusal(
            RefusalReason::Unsupported,
            id,
            concerns,
            "obligation kind outside this route",
        )),
    }
}

/// Proves `goal` from the knowledge available at `point` and has the kernel
/// decide the certificate.
#[allow(clippy::too_many_arguments)]
fn decide(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
) -> Checked<Evidence> {
    let hypotheses = hypotheses(graph, tables, id, obligation, point)?;
    // Search and the kernel first see only the facts connected to the goal
    // (`connected`); the full set is tried only when that search fails, so
    // the narrowing never refuses an obligation the full set proves.
    let narrowed = connected(&goal, &hypotheses);
    if let Some(narrowed) = narrowed
        && let Ok(certificate) = search_certificate(
            context,
            &tables.values,
            id,
            obligation,
            &goal,
            &narrowed.assumptions,
            &narrowed.axioms_for(&goal),
            unreached,
            activity,
            None,
            false,
        )
    {
        return verify(context, id, obligation, goal, narrowed, certificate);
    }
    let certificate = search_certificate(
        context,
        &tables.values,
        id,
        obligation,
        &goal,
        &hypotheses.assumptions,
        &hypotheses.axioms_for(&goal),
        unreached,
        activity,
        None,
        true,
    )?;
    verify(context, id, obligation, goal, hypotheses, certificate)
}

/// A portable identity over scalar values may follow from the alternatives
/// in a premise. The bounded prover checks that inference against the exact
/// obligation. Place-dependent identities still need the storage checks in
/// the mathematical equality prover.
fn decide_identity(
    clause: &ClauseIdentity,
    mut certify: impl FnMut(Proposition) -> Checked<Discharged>,
    derive: impl FnOnce() -> Checked<Discharged>,
) -> Checked<Discharged> {
    if clause.integer_subjects().is_some() {
        return match certify(Proposition::DeclarationIdentity(clause.clone())) {
            Err(refused) if matches!(refused.reason, RefusalReason::Unproved(_)) => derive(),
            verdict => verdict,
        };
    }
    let refused = match derive() {
        Ok(proof) => return Ok(proof),
        Err(refused) => refused,
    };
    if !matches!(
        refused.reason,
        RefusalReason::Unproved(UnprovedCause::NoDerivation)
    ) || !clause.is_portable()
    {
        return Err(refused);
    }
    let goal = Proposition::DeclarationIdentity(clause.clone());
    // The value walk is incomplete if any operand depends directly on storage.
    if !goal.visit_value_ids(|_| {}) {
        return Err(refused);
    }
    match certify(goal) {
        Err(error)
            if matches!(
                error.reason,
                RefusalReason::Unproved(
                    UnprovedCause::NoDerivation | UnprovedCause::NoRuleForGoalForm
                )
            ) =>
        {
            Err(refused)
        }
        verdict => verdict,
    }
}

pub(crate) struct CachedArrivalEvidence {
    goal: Proposition,
    used_assumptions: Vec<Proposition>,
    used_axioms: Vec<Proposition>,
    certificate: CertificateEnvelope,
    fact: AcceptedFact,
}

impl CachedArrivalEvidence {
    fn resolve(&self, goal: &Proposition, hypotheses: &Hypotheses) -> Option<Evidence> {
        if self.goal != *goal {
            return None;
        }
        let mut assumption_rows = Vec::with_capacity(self.used_assumptions.len());
        for needed in &self.used_assumptions {
            let pos = hypotheses.assumptions.iter().position(|p| p == needed)?;
            assumption_rows.push(hypotheses.assumption_rows[pos]);
        }
        let mut axiom_rows = Vec::with_capacity(self.used_axioms.len());
        for needed in &self.used_axioms {
            let pos = hypotheses.axioms.iter().position(|p| p == needed)?;
            axiom_rows.push(hypotheses.axiom_rows[pos]);
        }
        Some(Evidence {
            goal: goal.clone(),
            assumptions: assumption_rows,
            axioms: axiom_rows,
            certificate: self.certificate.clone(),
            fact: self.fact.clone(),
        })
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn decide_indexed_cached(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    unreached: &[ValueId],
    cache: &std::sync::Mutex<Vec<Option<CachedArrivalEvidence>>>,
    slot: usize,
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<Evidence> {
    if goal == Proposition::Truth {
        return decide_indexed(
            context,
            graph,
            tables,
            knowledge,
            id,
            obligation,
            point,
            goal,
            unreached,
            activity,
            counterexamples,
        );
    }
    let lookup = |goal: &Proposition, hypotheses: &Hypotheses| -> Option<Evidence> {
        let guard = cache.lock().expect("verified arrivals cache");
        guard
            .get(slot)
            .and_then(|entry| entry.as_ref())
            .and_then(|entry| entry.resolve(goal, hypotheses))
    };
    let store = |goal: &Proposition, hypotheses: &Hypotheses, evidence: &Evidence| {
        let mut used_assumptions = Vec::with_capacity(evidence.assumptions.len());
        for row in &evidence.assumptions {
            let Some(pos) = hypotheses.assumption_rows.iter().position(|r| r == row) else {
                return;
            };
            used_assumptions.push(hypotheses.assumptions[pos].clone());
        }
        let mut used_axioms = Vec::with_capacity(evidence.axioms.len());
        for row in &evidence.axioms {
            let Some(pos) = hypotheses.axiom_rows.iter().position(|r| r == row) else {
                return;
            };
            used_axioms.push(hypotheses.axioms[pos].clone());
        }
        let mut guard = cache.lock().expect("verified arrivals cache");
        if let Some(cell) = guard.get_mut(slot) {
            *cell = Some(CachedArrivalEvidence {
                goal: goal.clone(),
                used_assumptions,
                used_axioms,
                certificate: evidence.certificate.clone(),
                fact: evidence.fact.clone(),
            });
        }
    };
    let concerns = Construct::Obligation(obligation);
    match knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)? {
        NarrowedKnowledge::Narrowed(narrowed) => {
            if let Some(evidence) = lookup(&goal, &narrowed) {
                return Ok(evidence);
            }
            if let Ok(certificate) = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &narrowed.assumptions,
                &narrowed.axioms_for(&goal),
                unreached,
                activity,
                None,
                false,
            ) {
                let goal_copy = goal.clone();
                let narrowed_copy = narrowed.clone();
                let evidence =
                    verify_compacted(context, id, obligation, goal, narrowed, certificate)?;
                store(&goal_copy, &narrowed_copy, &evidence);
                return Ok(evidence);
            }
            let full = knowledge.full(graph, tables, id, concerns, point)?;
            if let Some(evidence) = lookup(&goal, &full) {
                return Ok(evidence);
            }
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &full.assumptions,
                &full.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                true,
            )?;
            let goal_copy = goal.clone();
            let full_copy = full.clone();
            let evidence = verify_compacted(context, id, obligation, goal, full, certificate)?;
            store(&goal_copy, &full_copy, &evidence);
            Ok(evidence)
        }
        NarrowedKnowledge::All(hypotheses) => {
            if let Some(evidence) = lookup(&goal, &hypotheses) {
                return Ok(evidence);
            }
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &hypotheses.assumptions,
                &hypotheses.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                true,
            )?;
            let goal_copy = goal.clone();
            let hypotheses_copy = hypotheses.clone();
            let evidence =
                verify_compacted(context, id, obligation, goal, hypotheses, certificate)?;
            store(&goal_copy, &hypotheses_copy, &evidence);
            Ok(evidence)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn decide_indexed(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
    goal: Proposition,
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
) -> Checked<Evidence> {
    let concerns = Construct::Obligation(obligation);
    match knowledge.narrowed_or_full(graph, tables, id, concerns, point, &goal)? {
        NarrowedKnowledge::Narrowed(narrowed) => {
            if let Ok(certificate) = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &narrowed.assumptions,
                &narrowed.axioms_for(&goal),
                unreached,
                activity,
                None,
                false,
            ) {
                return verify(context, id, obligation, goal, narrowed, certificate);
            }
            let full = knowledge.full(graph, tables, id, concerns, point)?;
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &full.assumptions,
                &full.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                true,
            )?;
            verify(context, id, obligation, goal, full, certificate)
        }
        NarrowedKnowledge::All(hypotheses) => {
            let certificate = search_certificate(
                context,
                &tables.values,
                id,
                obligation,
                &goal,
                &hypotheses.assumptions,
                &hypotheses.axioms_for(&goal),
                unreached,
                activity,
                counterexamples,
                true,
            )?;
            verify(context, id, obligation, goal, hypotheses, certificate)
        }
    }
}

/// Whether every case name a payload access rests on is proved true where
/// the access stands (`places::CaseGoal`). The proof is searched and
/// accepted by the kernel from the knowledge available there, as an
/// obligation's is; the access is a storage use, not an obligation row, so
/// no certificate is kept. `Err` is a defect of the tables, not the program.
fn decide_case_goal(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    knowledge: &mut KnowledgeIndex<'_>,
    id: MachineId,
    goal: &places::CaseGoal,
    activity: &mut ProofSearchActivity,
) -> Checked<bool> {
    let mut accepted = |hypotheses: &Hypotheses, statement: &Proposition| {
        prove::Prover::new(
            context,
            &hypotheses.assumptions,
            &hypotheses.axioms,
            &tables.values,
            activity,
        )
        .prove(statement)
        .is_ok_and(|proof| {
            proof_admission::accept_certificate(
                context,
                statement,
                &hypotheses.assumptions,
                &hypotheses.axioms,
                &proof,
            )
            .is_ok()
        })
    };
    for name in &goal.names {
        let statement = Proposition::Equal(
            ScalarTerm::value(*name, ScalarType::Boolean),
            ScalarTerm::Boolean(true),
        );
        let proved =
            match knowledge.narrowed_or_full(graph, tables, id, goal.at, goal.point, &statement)? {
                NarrowedKnowledge::Narrowed(narrowed) => {
                    accepted(&narrowed, &statement) || {
                        let full = knowledge.full(graph, tables, id, goal.at, goal.point)?;
                        accepted(&full, &statement)
                    }
                }
                NarrowedKnowledge::All(hypotheses) => accepted(&hypotheses, &statement),
            };
        if !proved {
            return Ok(false);
        }
    }
    Ok(true)
}

enum NarrowedKnowledge {
    Narrowed(Hypotheses),
    All(Hypotheses),
}

#[derive(Clone, Copy)]
struct BlockKnowledgeRow {
    pos: usize,
    row_idx: u32,
}

#[derive(Clone, Copy)]
enum RowLocation {
    Block {
        block: semantic_vocabulary::BlockId,
        pos: usize,
    },
    EdgeDominated {
        target: semantic_vocabulary::BlockId,
    },
    ExactEdge,
    Cleanup,
}

#[derive(Clone, Copy)]
struct ValueRowRef {
    traversal_start: usize,
    pos: usize,
    row_idx: u32,
}

struct KnowledgeIndex<'a> {
    row_ids: Vec<KnowledgeId>,
    row_points: Vec<ProgramPoint>,
    row_is_axiom: Vec<bool>,
    propositions: &'a terminal_check_tables::MachinePropositions,
    row_props: Vec<Option<terminal_check_tables::FactId>>,
    row_locations: Vec<RowLocation>,
    bad_rows: Vec<(KnowledgeId, ProgramPoint)>,
    block_rows: Vec<Vec<BlockKnowledgeRow>>,
    edge_target_rows: Vec<Vec<u32>>,
    exact_edge_rows: Vec<(semantic_vocabulary::EdgeId, u32)>,
    cleanup_rows: Vec<u32>,
    strict_dom_block_count: Vec<usize>,
    strict_dom_edge_count: Vec<usize>,
    has_edge_or_cleanup_rows: bool,
    distinct_values: Vec<ValueId>,
    val_dense: Vec<u32>,
    val_row_ranges: Vec<(u32, u32)>,
    val_rows: Vec<ValueRowRef>,
    row_val_ranges: Vec<(u32, u32)>,
    row_vals: Vec<u32>,
    always_kept: Vec<u32>,
    visited_val: Vec<u32>,
    visited_row: Vec<u32>,
    stamp: u32,
    queue: Vec<u32>,
    kept_rows: Vec<u32>,
    goal_vals: Vec<ValueId>,
}

impl<'a> KnowledgeIndex<'a> {
    fn new(graph: &Graph, tables: &'a MachineTables) -> Checked<Self> {
        let block_count = graph.block_count();
        let row_count = tables.knowledge.len();
        let mut row_ids = Vec::with_capacity(row_count);
        let mut row_points = Vec::with_capacity(row_count);
        let mut row_is_axiom = Vec::with_capacity(row_count);
        let mut row_props = Vec::with_capacity(row_count);
        let mut row_locations = Vec::with_capacity(row_count);
        let mut bad_rows = Vec::new();
        let mut block_rows = vec![Vec::new(); block_count];
        let mut edge_target_rows = vec![Vec::new(); block_count];
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        let mut always_kept = Vec::new();
        let mut raw_row_vals: Vec<(ValueId, usize, usize, u32)> = Vec::new();
        let mut distinct_values = Vec::new();
        let mut row_complete = Vec::with_capacity(row_count);
        let mut row_val_slices = Vec::with_capacity(row_count);
        let mut flat_raw_vals = Vec::new();

        for (row_pos, (row, knowledge_row)) in tables.knowledge.iter().enumerate() {
            let row_idx = u32::try_from(row_pos).unwrap_or(u32::MAX);
            row_ids.push(row);
            row_points.push(knowledge_row.available_from);
            row_is_axiom.push(matches!(
                knowledge_row.justification,
                Justification::OperationSemantics(_)
            ));
            let inputs = tables
                .propositions
                .value_inputs(knowledge_row.proposition)
                .filter(|(values, _)| {
                    !values.iter().any(|value| {
                        tables
                            .values
                            .get(*value)
                            .is_some_and(|row| row.rigid.is_some())
                    })
                });
            if inputs.is_none() {
                bad_rows.push((row, knowledge_row.available_from));
            }
            row_props.push(inputs.map(|_| knowledge_row.proposition));
            let (location, sort_start, sort_pos) = match knowledge_row.available_from {
                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                    let (block, pos, dom) =
                        graph.locate_with_dominance_info(knowledge_row.available_from)?;
                    block_rows[usize::try_from(block.get() - 1).unwrap_or(usize::MAX)]
                        .push(BlockKnowledgeRow { pos, row_idx });
                    (
                        RowLocation::Block { block, pos },
                        dom.traversal_start(),
                        pos,
                    )
                }
                ProgramPoint::Edge(edge) => {
                    exact_edge_rows.push((edge, row_idx));
                    if let Some(target) = graph.edge_dominator(edge)? {
                        edge_target_rows[usize::try_from(target.get() - 1).unwrap_or(usize::MAX)]
                            .push(row_idx);
                        (RowLocation::EdgeDominated { target }, 0, 0)
                    } else {
                        (RowLocation::ExactEdge, 0, 0)
                    }
                }
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    cleanup_rows.push(row_idx);
                    (RowLocation::Cleanup, 0, 0)
                }
            };
            row_locations.push(location);
            let start = flat_raw_vals.len() as u32;
            if let Some((values, complete)) = inputs {
                if !complete || values.is_empty() {
                    always_kept.push(row_idx);
                    row_complete.push(false);
                } else {
                    for &val in values {
                        distinct_values.push(val);
                        flat_raw_vals.push(val);
                        raw_row_vals.push((val, sort_start, sort_pos, row_idx));
                    }
                    row_complete.push(true);
                }
            } else {
                row_complete.push(false);
            }
            row_val_slices.push((start, flat_raw_vals.len() as u32));
        }

        for rows in &mut block_rows {
            rows.sort_unstable_by_key(|row| (row.pos, row.row_idx));
        }
        exact_edge_rows.sort_unstable();

        let mut by_preorder = (0..block_count).collect::<Vec<_>>();
        by_preorder.sort_unstable_by_key(|&slot| {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            graph
                .dominance_of(block)
                .map_or(0, |dom| dom.traversal_start())
        });
        let mut strict_dom_block_count = vec![0usize; block_count];
        let mut strict_dom_edge_count = vec![0usize; block_count];
        for slot in by_preorder {
            let block = BlockId::new(slot as u64 + 1).expect("dense block identity");
            if let Some(parent) = graph.immediate_dominator(block)? {
                let p_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                strict_dom_block_count[slot] =
                    strict_dom_block_count[p_slot] + block_rows[p_slot].len();
                strict_dom_edge_count[slot] =
                    strict_dom_edge_count[p_slot] + edge_target_rows[p_slot].len();
            }
        }
        let has_edge_or_cleanup_rows = !cleanup_rows.is_empty()
            || !exact_edge_rows.is_empty()
            || edge_target_rows.iter().any(|rows| !rows.is_empty());

        distinct_values.sort_unstable();
        distinct_values.dedup();
        let max_val_slot = distinct_values
            .last()
            .and_then(|val| usize::try_from(val.get() - 1).ok())
            .unwrap_or(0);
        let mut val_dense =
            if !distinct_values.is_empty() && max_val_slot <= distinct_values.len() * 4 + 64 {
                let mut map = vec![u32::MAX; max_val_slot + 1];
                for (dense, &val) in distinct_values.iter().enumerate() {
                    map[usize::try_from(val.get() - 1).expect("bounded value id")] = dense as u32;
                }
                map
            } else {
                Vec::new()
            };
        let lookup_val = |val: ValueId| -> Option<u32> {
            if !val_dense.is_empty() {
                let slot = usize::try_from(val.get() - 1).ok()?;
                let mapped = *val_dense.get(slot)?;
                (mapped != u32::MAX).then_some(mapped)
            } else {
                distinct_values
                    .binary_search(&val)
                    .ok()
                    .map(|idx| idx as u32)
            }
        };

        let mut val_row_ranges = vec![(0u32, 0u32); distinct_values.len()];
        let mut counts = vec![0u32; distinct_values.len()];
        for &(val, _, _, _) in &raw_row_vals {
            if let Some(dense) = lookup_val(val) {
                counts[dense as usize] += 1;
            }
        }
        let mut offset = 0u32;
        for (dense, &count) in counts.iter().enumerate() {
            val_row_ranges[dense] = (offset, offset + count);
            offset += count;
        }
        let mut write_pos = val_row_ranges
            .iter()
            .map(|(start, _)| *start)
            .collect::<Vec<_>>();
        let mut val_rows = vec![
            ValueRowRef {
                traversal_start: 0,
                pos: 0,
                row_idx: 0,
            };
            offset as usize
        ];
        for (val, traversal_start, pos, row_idx) in raw_row_vals {
            if let Some(dense) = lookup_val(val) {
                let slot = write_pos[dense as usize] as usize;
                write_pos[dense as usize] += 1;
                val_rows[slot] = ValueRowRef {
                    traversal_start,
                    pos,
                    row_idx,
                };
            }
        }
        for &(start, end) in &val_row_ranges {
            val_rows[start as usize..end as usize]
                .sort_unstable_by_key(|entry| (entry.traversal_start, entry.pos, entry.row_idx));
        }

        let mut row_val_ranges = Vec::with_capacity(row_count);
        let mut row_vals = Vec::with_capacity(flat_raw_vals.len());
        for row_idx in 0..row_count {
            let (raw_start, raw_end) = row_val_slices[row_idx];
            let out_start = row_vals.len() as u32;
            if row_complete[row_idx] {
                for &val in &flat_raw_vals[raw_start as usize..raw_end as usize] {
                    if let Some(dense) = lookup_val(val) {
                        row_vals.push(dense);
                    }
                }
            }
            row_val_ranges.push((out_start, row_vals.len() as u32));
        }
        let _ = &mut val_dense;
        let distinct_count = distinct_values.len();

        Ok(Self {
            row_ids,
            row_points,
            row_is_axiom,
            propositions: &tables.propositions,
            row_props,
            row_locations,
            bad_rows,
            block_rows,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            strict_dom_block_count,
            strict_dom_edge_count,
            has_edge_or_cleanup_rows,
            distinct_values,
            val_dense,
            val_row_ranges,
            val_rows,
            row_val_ranges,
            row_vals,
            always_kept,
            visited_val: vec![0u32; distinct_count],
            visited_row: vec![0u32; row_count],
            stamp: 0,
            queue: Vec::new(),
            kept_rows: Vec::new(),
            goal_vals: Vec::new(),
        })
    }

    fn lookup_val(&self, val: ValueId) -> Option<u32> {
        if !self.val_dense.is_empty() {
            let slot = usize::try_from(val.get() - 1).ok()?;
            let mapped = *self.val_dense.get(slot)?;
            (mapped != u32::MAX).then_some(mapped)
        } else {
            self.distinct_values
                .binary_search(&val)
                .ok()
                .map(|idx| idx as u32)
        }
    }

    fn check_bad_rows(
        &self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<()> {
        if self.bad_rows.is_empty() {
            return Ok(());
        }
        for &(row, available_from) in &self.bad_rows {
            if !graph.dominates(available_from, point)? {
                continue;
            }
            let proposition = knowledge_proposition(tables, row).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "knowledge row has no proposition",
                )
            })?;
            concrete(tables, id, concerns, &proposition)?;
        }
        Ok(())
    }

    fn dominates_row(
        &self,
        graph: &Graph,
        row_idx: usize,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<bool> {
        match self.row_locations[row_idx] {
            RowLocation::Block { block, pos } => {
                if block == used_block {
                    Ok(pos <= used_pos)
                } else {
                    Ok(graph.dominance_of(block)?.dominates(used_dom))
                }
            }
            RowLocation::EdgeDominated { .. } | RowLocation::ExactEdge | RowLocation::Cleanup => {
                graph.dominates(self.row_points[row_idx], point)
            }
        }
    }

    fn count_dominating(
        &self,
        graph: &Graph,
        point: ProgramPoint,
        used_block: semantic_vocabulary::BlockId,
        used_pos: usize,
        used_dom: &terminal_semantics::control_graph::DominanceInterval,
    ) -> Checked<usize> {
        let used_slot = usize::try_from(used_block.get() - 1).unwrap_or(usize::MAX);
        let mut total = self.strict_dom_block_count[used_slot]
            + self.block_rows[used_slot].partition_point(|row| row.pos <= used_pos);
        if !self.has_edge_or_cleanup_rows {
            return Ok(total);
        }
        let is_cleanup_or_edge = matches!(
            point,
            ProgramPoint::BeforeCleanup { .. }
                | ProgramPoint::AfterCleanup { .. }
                | ProgramPoint::Edge(_)
        );
        if !is_cleanup_or_edge {
            total += self.strict_dom_edge_count[used_slot] + self.edge_target_rows[used_slot].len();
        } else {
            let mut cur = Some(used_block);
            while let Some(block) = cur {
                let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
                for &row_idx in &self.edge_target_rows[slot] {
                    if graph.dominates(self.row_points[row_idx as usize], point)? {
                        total += 1;
                    }
                }
                cur = graph.immediate_dominator(block)?;
            }
            if let ProgramPoint::Edge(used_edge) = point {
                let start = self
                    .exact_edge_rows
                    .partition_point(|&(edge, _)| edge < used_edge);
                for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                    if edge != used_edge {
                        break;
                    }
                    let already_counted = match self.row_locations[row_idx as usize] {
                        RowLocation::EdgeDominated { target } => {
                            graph.dominance_of(target)?.dominates(used_dom)
                        }
                        _ => false,
                    };
                    if !already_counted {
                        total += 1;
                    }
                }
            }
        }
        for &row_idx in &self.cleanup_rows {
            if graph.dominates(self.row_points[row_idx as usize], point)? {
                total += 1;
            }
        }
        Ok(total)
    }

    fn materialize(&self, rows: &[u32]) -> Hypotheses {
        let mut assumption_rows = Vec::new();
        let mut axiom_rows = Vec::new();
        let mut assumptions = Vec::new();
        let mut axioms = Vec::new();
        for &row_idx in rows {
            let idx = row_idx as usize;
            let row = self.row_ids[idx];
            let proposition = self
                .propositions
                .get(self.row_props[idx].expect("validated row"))
                .expect("validated proposition");
            if self.row_is_axiom[idx] {
                axiom_rows.push(row);
                axioms.push(proposition);
            } else {
                assumption_rows.push(row);
                assumptions.push(proposition);
            }
        }
        Hypotheses {
            assumption_rows,
            axiom_rows,
            assumptions,
            axioms,
        }
    }

    fn full(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
    ) -> Checked<Hypotheses> {
        self.check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        self.kept_rows.clear();
        let is_cleanup = matches!(
            point,
            ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. }
        );
        let mut cur = Some(used_block);
        while let Some(block) = cur {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = &self.block_rows[slot];
            let limit = if block == used_block {
                rows.partition_point(|row| row.pos <= used_pos)
            } else {
                rows.len()
            };
            for row in &rows[..limit] {
                self.kept_rows.push(row.row_idx);
            }
            for &row_idx in &self.edge_target_rows[slot] {
                if !is_cleanup || graph.dominates(self.row_points[row_idx as usize], point)? {
                    self.kept_rows.push(row_idx);
                }
            }
            cur = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(used_edge) = point {
            let start = self
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted = match self.row_locations[row_idx as usize] {
                    RowLocation::EdgeDominated { target } => {
                        graph.dominance_of(target)?.dominates(used_dom)
                    }
                    _ => false,
                };
                if !already_counted {
                    self.kept_rows.push(row_idx);
                }
            }
        }
        for &row_idx in &self.cleanup_rows {
            if graph.dominates(self.row_points[row_idx as usize], point)? {
                self.kept_rows.push(row_idx);
            }
        }
        self.kept_rows.sort_unstable();
        Ok(self.materialize(&self.kept_rows))
    }

    fn narrowed_or_full(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        goal: &Proposition,
    ) -> Checked<NarrowedKnowledge> {
        self.check_bad_rows(graph, tables, id, concerns, point)?;
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let used_start = used_dom.traversal_start();
        self.goal_vals.clear();
        if !goal.visit_value_ids(|value| self.goal_vals.push(value)) {
            return Ok(NarrowedKnowledge::All(
                self.full(graph, tables, id, concerns, point)?,
            ));
        }
        if self.stamp == u32::MAX {
            self.visited_val.fill(0);
            self.visited_row.fill(0);
            self.stamp = 1;
        } else {
            self.stamp += 1;
        }
        let stamp = self.stamp;
        self.queue.clear();
        self.kept_rows.clear();
        for &val in &self.goal_vals {
            if let Some(dense) = self.lookup_val(val)
                && self.visited_val[dense as usize] != stamp
            {
                self.visited_val[dense as usize] = stamp;
                self.queue.push(dense);
            }
        }
        while let Some(dense) = self.queue.pop() {
            let (start, end) = self.val_row_ranges[dense as usize];
            let entries = &self.val_rows[start as usize..end as usize];
            let limit = entries.partition_point(|entry| {
                (entry.traversal_start, entry.pos) <= (used_start, used_pos)
            });
            for entry in &entries[..limit] {
                let row_idx = entry.row_idx as usize;
                if self.visited_row[row_idx] == stamp {
                    continue;
                }
                self.visited_row[row_idx] = stamp;
                if !self.dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)? {
                    continue;
                }
                self.kept_rows.push(entry.row_idx);
                let (val_start, val_end) = self.row_val_ranges[row_idx];
                for &other_val in &self.row_vals[val_start as usize..val_end as usize] {
                    if self.visited_val[other_val as usize] != stamp {
                        self.visited_val[other_val as usize] = stamp;
                        self.queue.push(other_val);
                    }
                }
            }
        }
        for &row_idx in &self.always_kept {
            let idx = row_idx as usize;
            if self.visited_row[idx] != stamp
                && self.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
            {
                self.visited_row[idx] = stamp;
                self.kept_rows.push(row_idx);
            }
        }
        self.kept_rows.sort_unstable();
        let total = self.count_dominating(graph, point, used_block, used_pos, used_dom)?;
        let hypotheses = self.materialize(&self.kept_rows);
        if self.kept_rows.len() < total {
            Ok(NarrowedKnowledge::Narrowed(hypotheses))
        } else {
            Ok(NarrowedKnowledge::All(hypotheses))
        }
    }

    fn collect_narrowed_for_values(
        &mut self,
        graph: &Graph,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<()> {
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(point)?;
        let used_start = used_dom.traversal_start();
        if self.stamp == u32::MAX {
            self.visited_val.fill(0);
            self.visited_row.fill(0);
            self.stamp = 1;
        } else {
            self.stamp += 1;
        }
        let stamp = self.stamp;
        self.queue.clear();
        self.kept_rows.clear();
        for &val in values {
            if let Some(dense) = self.lookup_val(val)
                && self.visited_val[dense as usize] != stamp
            {
                self.visited_val[dense as usize] = stamp;
                self.queue.push(dense);
            }
        }
        while let Some(dense) = self.queue.pop() {
            let (start, end) = self.val_row_ranges[dense as usize];
            let entries = &self.val_rows[start as usize..end as usize];
            let limit = entries.partition_point(|entry| {
                (entry.traversal_start, entry.pos) <= (used_start, used_pos)
            });
            for entry in &entries[..limit] {
                let row_idx = entry.row_idx as usize;
                if self.visited_row[row_idx] == stamp {
                    continue;
                }
                self.visited_row[row_idx] = stamp;
                if !self.dominates_row(graph, row_idx, point, used_block, used_pos, used_dom)? {
                    continue;
                }
                self.kept_rows.push(entry.row_idx);
                let (val_start, val_end) = self.row_val_ranges[row_idx];
                for &other_val in &self.row_vals[val_start as usize..val_end as usize] {
                    if self.visited_val[other_val as usize] != stamp {
                        self.visited_val[other_val as usize] = stamp;
                        self.queue.push(other_val);
                    }
                }
            }
        }
        for &row_idx in &self.always_kept {
            let idx = row_idx as usize;
            if self.visited_row[idx] != stamp
                && self.dominates_row(graph, idx, point, used_block, used_pos, used_dom)?
            {
                self.visited_row[idx] = stamp;
                self.kept_rows.push(row_idx);
            }
        }
        self.kept_rows.sort_unstable();
        Ok(())
    }

    /// The dominating hypotheses connected to `values` (plus value-free facts).
    /// Used by `joins::argument_bounds` and `result_summaries` so large
    /// machines do not build a `Prover` over hundreds of unrelated facts.
    pub(crate) fn narrowed_for_values(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        concerns: Construct,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<Hypotheses> {
        self.check_bad_rows(graph, tables, id, concerns, point)?;
        self.collect_narrowed_for_values(graph, point, values)?;
        Ok(self.materialize(&self.kept_rows))
    }

    /// Dominating `(assumptions, axioms)` connected to `values` without
    /// rejecting rigid-value rows, used by `entry_inputs::derived`.
    pub(crate) fn narrowed_raw_for_values(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<(Vec<Proposition>, Vec<Proposition>)> {
        self.collect_narrowed_for_values(graph, point, values)?;
        let mut assumptions = Vec::new();
        let mut axioms = Vec::new();
        for &row_idx in &self.kept_rows {
            let idx = row_idx as usize;
            let row = tables
                .knowledge
                .get(self.row_ids[idx])
                .expect("indexed knowledge row");
            let proposition =
                tables
                    .propositions
                    .checked(row.proposition, id, Construct::Machine)?;
            if self.row_is_axiom[idx] {
                axioms.push(proposition);
            } else {
                assumptions.push(proposition);
            }
        }
        for &(row_id, available_from) in &self.bad_rows {
            if !graph.dominates(available_from, point)? {
                continue;
            }
            let row = tables.knowledge.get(row_id).expect("indexed bad row");
            let proposition =
                tables
                    .propositions
                    .checked(row.proposition, id, Construct::Machine)?;
            if matches!(row.justification, Justification::OperationSemantics(_)) {
                axioms.push(proposition);
            } else {
                assumptions.push(proposition);
            }
        }
        Ok((assumptions, axioms))
    }

    /// Dominating leaf conjuncts `(assumptions, axioms)` connected to `values`
    /// for `entry_inputs::known_at_indexed`.
    pub(crate) fn narrowed_leaves_for_values(
        &mut self,
        graph: &Graph,
        tables: &MachineTables,
        id: MachineId,
        point: ProgramPoint,
        values: &[ValueId],
    ) -> Checked<(Vec<Proposition>, Vec<Proposition>)> {
        self.collect_narrowed_for_values(graph, point, values)?;
        let mut assumptions = Vec::new();
        let mut axioms = Vec::new();
        for &row_idx in &self.kept_rows {
            let idx = row_idx as usize;
            let row = tables
                .knowledge
                .get(self.row_ids[idx])
                .expect("indexed knowledge row");
            let premises = if self.row_is_axiom[idx] {
                &mut axioms
            } else {
                &mut assumptions
            };
            if !tables.propositions.conjuncts(row.proposition, premises) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    "identity is past the end of this machine's table",
                ));
            }
        }
        for &(row_id, available_from) in &self.bad_rows {
            if !graph.dominates(available_from, point)? {
                continue;
            }
            let row = tables.knowledge.get(row_id).expect("indexed bad row");
            let premises = if matches!(row.justification, Justification::OperationSemantics(_)) {
                &mut axioms
            } else {
                &mut assumptions
            };
            if !tables.propositions.conjuncts(row.proposition, premises) {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    "identity is past the end of this machine's table",
                ));
            }
        }
        Ok((assumptions, axioms))
    }
}

/// The hypotheses that share a value with `goal`, directly or through a
/// chain of other hypotheses, plus every hypothesis that names no value.
/// `None` when that is all of them.
///
/// A long machine accumulates thousands of available facts (a layout plan
/// that fills a 64-entry record array has over 5,000), and the kernel
/// re-checks every certificate in the context of every premise it is given,
/// so passing all of them made each obligation cost time linear in the
/// machine's size. A fact whose values are disjoint from the goal's
/// component can only matter by contradicting the others; the caller keeps
/// that case by retrying with the full set. Dropping premises cannot make
/// the kernel accept more, and the evidence records exactly the rows used.
fn connected(goal: &Proposition, hypotheses: &Hypotheses) -> Option<Hypotheses> {
    let premises = || hypotheses.assumptions.iter().chain(&hypotheses.axioms);
    // Dense indices for every value named anywhere, then one union-find
    // pass joining each premise's values.
    let mut values = Vec::new();
    let mut complete = Vec::with_capacity(hypotheses.assumptions.len() + hypotheses.axioms.len());
    for premise in premises() {
        complete.push(premise.visit_value_ids(|value| values.push(value)));
    }
    if !goal.visit_value_ids(|value| values.push(value)) {
        return None;
    }
    values.sort_unstable();
    values.dedup();
    let index = |value: ValueId| values.binary_search(&value).ok();
    let mut parent = (0..values.len()).collect::<Vec<_>>();
    fn root(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        node
    }
    for premise in premises() {
        let mut first = None;
        premise.visit_value_ids(|value| {
            let Some(node) = index(value) else { return };
            let node = root(&mut parent, node);
            match first {
                None => first = Some(node),
                Some(other) => parent[node] = root(&mut parent, other),
            }
        });
    }
    let mut goal_roots = Vec::new();
    goal.visit_value_ids(|value| {
        if let Some(node) = index(value) {
            goal_roots.push(root(&mut parent, node));
        }
    });
    goal_roots.sort_unstable();
    goal_roots.dedup();
    // A premise is kept when it names no value, could not be enumerated, or
    // names a value of the goal's component.
    let mut keep = |premise: &Proposition, complete: bool| {
        let mut named = false;
        let mut joined = false;
        premise.visit_value_ids(|value| {
            named = true;
            if let Some(node) = index(value) {
                joined |= goal_roots.binary_search(&root(&mut parent, node)).is_ok();
            }
        });
        !complete || !named || joined
    };
    let mut narrowed = Hypotheses {
        assumption_rows: Vec::new(),
        axiom_rows: Vec::new(),
        assumptions: Vec::new(),
        axioms: Vec::new(),
    };
    let (assumption_complete, axiom_complete) = complete.split_at(hypotheses.assumptions.len());
    for ((premise, row), complete) in hypotheses
        .assumptions
        .iter()
        .zip(&hypotheses.assumption_rows)
        .zip(assumption_complete)
    {
        if keep(premise, *complete) {
            narrowed.assumptions.push(premise.clone());
            narrowed.assumption_rows.push(*row);
        }
    }
    for ((premise, row), complete) in hypotheses
        .axioms
        .iter()
        .zip(&hypotheses.axiom_rows)
        .zip(axiom_complete)
    {
        if keep(premise, *complete) {
            narrowed.axioms.push(premise.clone());
            narrowed.axiom_rows.push(*row);
        }
    }
    (narrowed.assumptions.len() + narrowed.axioms.len()
        < hypotheses.assumptions.len() + hypotheses.axioms.len())
    .then_some(narrowed)
}

fn record_counterexample(
    counterexamples: &mut Vec<(ObligationId, prove::OrderCounterexample)>,
    obligation: ObligationId,
    counterexample: prove::OrderCounterexample,
) {
    if let Some((_, existing)) = counterexamples
        .iter_mut()
        .find(|(existing_id, _)| *existing_id == obligation)
    {
        *existing = counterexample;
    } else {
        counterexamples.push((obligation, counterexample));
    }
}

fn format_raw_counterexample(counterexample: &prove::OrderCounterexample) -> String {
    counterexample
        .assignments
        .iter()
        .map(|(subject, value)| match subject {
            prove::CounterexampleSubject::Value(id) => format!("v{} = {value}", id.get()),
            prove::CounterexampleSubject::Read(term) => format!("{term:?} = {value}"),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// Declaration formation and executable obligations search the same proof
/// rules. Their callers provide the exact typed inputs and independent facts;
/// the resulting certificate still needs the kernel's acceptance.
#[allow(clippy::too_many_arguments)]
fn search_certificate(
    context: &PropositionContext,
    values: &dyn known::ProofValues,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    unreached: &[ValueId],
    activity: &mut ProofSearchActivity,
    counterexamples: Option<&mut Vec<(ObligationId, prove::OrderCounterexample)>>,
    diagnose: bool,
) -> Checked<CertificateEnvelope> {
    let mut prover = prove::Prover::new(context, assumptions, axioms, values, activity);
    let proof = prover.prove(goal).map_err(|reason| {
        if !diagnose {
            return unproved(
                id,
                obligation,
                UnprovedCause::NoDerivation,
                reason.to_owned(),
            );
        }
        // Classified by the goal's form, not by which search path failed
        // last, so the outcome does not depend on search order: the form as
        // written, and the form of the operations that define the values it
        // names (`prove::reach`).
        if prover.steps_exhausted() {
            return unproved(
                id,
                obligation,
                UnprovedCause::GoalStepsExhausted {
                    limit: prover.step_limit(),
                },
                reason.to_owned(),
            );
        }
        if prover.establishes_opposite_boolean(goal) {
            return unproved(
                id,
                obligation,
                UnprovedCause::NoDerivation,
                "the established Boolean value is the opposite of the required value".to_owned(),
            );
        }
        if prover.proves_modular_offset(goal) {
            return unproved(
                id,
                obligation,
                UnprovedCause::NoDerivation,
                "the two sides differ by a proved nonzero offset at the declared integer width"
                    .to_owned(),
            );
        }
        if diagnose {
            if let Some(counterexample) = prover.order_counterexample(goal) {
                let detail = match counterexamples {
                    Some(out) => {
                        record_counterexample(out, obligation, counterexample);
                        "does not follow from the premises in scope".to_owned()
                    }
                    None => format!(
                        "does not follow from the premises in scope (counterexample: {})",
                        format_raw_counterexample(&counterexample)
                    ),
                };
                return unproved(id, obligation, UnprovedCause::NoDerivation, detail);
            }
            if prover.floor_only() {
                let mut probe_activity = ProofSearchActivity::default();
                let mut probe_prover =
                    prove::Prover::new(context, assumptions, axioms, values, &mut probe_activity);
                if let Ok(default_proof) = probe_prover.prove(goal)
                    && proof_admission::accept_certificate(
                        context,
                        goal,
                        assumptions,
                        axioms,
                        &default_proof,
                    )
                    .is_ok()
                {
                    return unproved(
                        id,
                        obligation,
                        UnprovedCause::NoDerivation,
                        "requires automation beyond the required automatic discharge floor; \
                         cite a lemma, branch, or strengthen premises"
                            .to_owned(),
                    );
                }
            }
        }
        let cause = if prover.has_rules_for(goal) && !prover.beyond_rules(goal, unreached) {
            UnprovedCause::NoDerivation
        } else if prover.has_input_counterexample(goal, unreached) {
            return unproved(
                id,
                obligation,
                UnprovedCause::NoDerivation,
                "an input allowed by the stated premises violates this obligation".to_owned(),
            );
        } else {
            UnprovedCause::NoRuleForGoalForm
        };
        unproved(id, obligation, cause, reason.to_owned())
    })?;
    let identity = EvidenceIdentity::new(obligation.get()).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Obligation(obligation),
            "obligation identity is not an evidence identity",
        )
    })?;
    Ok(CertificateEnvelope {
        identity,
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    })
}

fn unproved(
    id: MachineId,
    obligation: ObligationId,
    cause: UnprovedCause,
    detail: String,
) -> Refusal {
    Refusal {
        reason: RefusalReason::Unproved(cause),
        site: terminal_check_tables::RefusalSite::Machine(id, Construct::Obligation(obligation)),
        source_span: None,
        detail,
        obligation: None,
    }
}

/// Kernel axioms for an already formed obligation. Its observations retain
/// their own bounds regardless of what the enclosing comparison asks for.
/// Observation facts follow the graph facts in first occurrence order so
/// explicit proof replay can reconstruct the same positions.
fn formed_observation_axioms<'a>(
    goal: &Proposition,
    graph_axioms: impl Into<std::borrow::Cow<'a, [Proposition]>>,
) -> std::borrow::Cow<'a, [Proposition]> {
    let mut axioms = graph_axioms.into();
    let graph_count = axioms.len();
    goal.visit_scalar_terms(|subject| {
        if let ScalarTerm::StructuralRead { path, .. } = subject
            && let Some(bound) = terminal_semantics::structural_observation_bound(path, subject)
            && !axioms[graph_count..].contains(&bound)
        {
            axioms.to_mut().push(bound);
        }
    });
    axioms
}

/// The knowledge available where an obligation sits, split as the kernel
/// takes it: assumptions and semantic axioms, with their rows.
#[derive(Clone)]
pub(crate) struct Hypotheses {
    pub(crate) assumption_rows: Vec<KnowledgeId>,
    pub(crate) axiom_rows: Vec<KnowledgeId>,
    pub(crate) assumptions: Vec<Proposition>,
    pub(crate) axioms: Vec<Proposition>,
}

impl Hypotheses {
    fn axioms_for(&self, formed_goal: &Proposition) -> std::borrow::Cow<'_, [Proposition]> {
        formed_observation_axioms(formed_goal, self.axioms.as_slice())
    }
}

pub(crate) fn hypotheses(
    graph: &Graph,
    tables: &MachineTables,
    id: MachineId,
    obligation: ObligationId,
    point: ProgramPoint,
) -> Checked<Hypotheses> {
    let mut assumption_rows = Vec::new();
    let mut axiom_rows = Vec::new();
    let mut assumptions = Vec::new();
    let mut axioms = Vec::new();
    for (row, knowledge_row) in tables.knowledge.iter() {
        if !graph.dominates(knowledge_row.available_from, point)? {
            continue;
        }
        let proposition = knowledge_proposition(tables, row).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Obligation(obligation),
                "knowledge row has no proposition",
            )
        })?;
        concrete(tables, id, Construct::Obligation(obligation), &proposition)?;
        match knowledge_row.justification {
            Justification::OperationSemantics(_) => {
                axiom_rows.push(row);
                axioms.push(proposition);
            }
            Justification::EntryRequirement { .. }
            | Justification::FormalType
            | Justification::TheoremGuarantee { .. }
            | Justification::CalleeGuarantee { .. }
            | Justification::CallCongruence { .. }
            | Justification::RealizationGuarantee { .. }
            | Justification::BranchCondition { .. }
            | Justification::ExcludedDispatchCase { .. }
            | Justification::DispatchBinding { .. }
            | Justification::BlockInvariant { .. }
            | Justification::Derived { .. } => {
                assumption_rows.push(row);
                assumptions.push(proposition);
            }
        }
    }
    Ok(Hypotheses {
        assumption_rows,
        axiom_rows,
        assumptions,
        axioms,
    })
}

/// Collect every ambient assumption index (`< ambient_count`) and graph axiom
/// index (`< graph_axiom_count`) referenced by `node`. Returns `false` if a
/// rule with non-standard indexing is present so the caller keeps the full
/// hypotheses intact.
fn collect_referenced_indices(
    node: &terminal_psi::ProofNode,
    ambient_count: usize,
    graph_axiom_count: usize,
    assumptions: &mut Vec<usize>,
    axioms: &mut Vec<usize>,
) -> bool {
    use terminal_psi::ProofRule;
    match &node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_) => true,
        ProofRule::Assumption { index } => {
            if *index < ambient_count {
                assumptions.push(*index);
            }
            true
        }
        ProofRule::SemanticAxiom { index } => {
            if *index < graph_axiom_count {
                axioms.push(*index);
            }
            true
        }
        ProofRule::FloatIntegerConversion { premise, computed } => {
            collect_referenced_indices(
                premise,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            ) && computed.as_deref().is_none_or(|c| {
                collect_referenced_indices(c, ambient_count, graph_axiom_count, assumptions, axioms)
            })
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            collect_referenced_indices(
                premise,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            ) && equalities.iter().all(|e| {
                collect_referenced_indices(e, ambient_count, graph_axiom_count, assumptions, axioms)
            })
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => collect_referenced_indices(
            premise,
            ambient_count,
            graph_axiom_count,
            assumptions,
            axioms,
        ),
        ProofRule::ConjunctionElimination { conjunction, .. } => collect_referenced_indices(
            conjunction,
            ambient_count,
            graph_axiom_count,
            assumptions,
            axioms,
        ),
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => nodes.iter().all(|n| {
            collect_referenced_indices(n, ambient_count, graph_axiom_count, assumptions, axioms)
        }),
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            collect_referenced_indices(
                disjunction,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            ) && branches.iter().all(|b| {
                collect_referenced_indices(b, ambient_count, graph_axiom_count, assumptions, axioms)
            })
        }
        ProofRule::ImplicationElimination {
            implication: a,
            premise: b,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: a,
            middle_equals_right: b,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: a,
            backward: b,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: a,
            positive: b,
        }
        | ProofRule::IntegerAddOrder {
            sum: a,
            positive: b,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: a,
            middle_less_or_equal_right: b,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: a,
            middle_to_right: b,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: a,
            equality: b,
            ..
        } => {
            collect_referenced_indices(a, ambient_count, graph_axiom_count, assumptions, axioms)
                && collect_referenced_indices(
                    b,
                    ambient_count,
                    graph_axiom_count,
                    assumptions,
                    axioms,
                )
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            collect_referenced_indices(
                smaller,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            ) && collect_referenced_indices(
                larger,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            ) && collect_referenced_indices(
                order,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            )
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            for &idx in &witness.definition_axioms {
                if idx < graph_axiom_count {
                    axioms.push(idx);
                }
            }
            for idx in witness.literal_axioms.iter().flatten().copied() {
                if idx < graph_axiom_count {
                    axioms.push(idx);
                }
            }
            collect_referenced_indices(
                root_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            )
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => {
            if *definition_axiom < graph_axiom_count {
                axioms.push(*definition_axiom);
            }
            collect_referenced_indices(
                left_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            ) && collect_referenced_indices(
                right_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            )
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            for &idx in &witness.definition_axioms {
                if idx < graph_axiom_count {
                    axioms.push(idx);
                }
            }
            collect_referenced_indices(
                root_bound,
                ambient_count,
                graph_axiom_count,
                assumptions,
                axioms,
            )
        }
        ProofRule::IntegerCorrelatedForbiddenRoots { .. } => false,
    }
}

fn remap_proof_indices(
    node: &mut terminal_psi::ProofNode,
    old_ambient: usize,
    old_graph_axioms: usize,
    kept_assumptions: &[usize],
    kept_axioms: &[usize],
) {
    use terminal_psi::ProofRule;
    let map_assumption = |index: &mut usize| {
        if *index < old_ambient {
            *index = kept_assumptions
                .binary_search(index)
                .expect("collected ambient assumption index");
        } else {
            *index = kept_assumptions.len() + (*index - old_ambient);
        }
    };
    let map_axiom = |index: &mut usize| {
        if *index < old_graph_axioms {
            *index = kept_axioms
                .binary_search(index)
                .expect("collected graph axiom index");
        } else {
            *index = kept_axioms.len() + (*index - old_graph_axioms);
        }
    };
    match &mut node.rule {
        ProofRule::IntegerFloatExact
        | ProofRule::StructuralCaseExhaustion
        | ProofRule::Primitive(_)
        | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        ProofRule::Assumption { index } => map_assumption(index),
        ProofRule::SemanticAxiom { index } => map_axiom(index),
        ProofRule::FloatIntegerConversion { premise, computed } => {
            remap_proof_indices(
                premise,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            if let Some(c) = computed {
                remap_proof_indices(
                    c,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                );
            }
        }
        ProofRule::ValueEqualityTransport {
            premise,
            equalities,
        } => {
            remap_proof_indices(
                premise,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            for e in equalities {
                remap_proof_indices(
                    e,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                );
            }
        }
        ProofRule::PredicateDenotation { premise }
        | ProofRule::DisjunctionIntroduction {
            disjunct: premise, ..
        }
        | ProofRule::ImplicationIntroduction { body: premise }
        | ProofRule::EqualitySymmetry { equality: premise }
        | ProofRule::IntegerOrderWeakening { relation: premise }
        | ProofRule::IntegerOrderDiscreteness { relation: premise }
        | ProofRule::IntegerMathOrderTranslation {
            relation: premise, ..
        }
        | ProofRule::IntegerPowerOfTwoOrder { order: premise } => {
            remap_proof_indices(
                premise,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
        ProofRule::ConjunctionElimination { conjunction, .. } => {
            remap_proof_indices(
                std::sync::Arc::make_mut(conjunction),
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
        ProofRule::ConjunctionIntroduction(nodes)
        | ProofRule::IeeeFloatOrderChain(nodes)
        | ProofRule::FloatMeaningNormalization(nodes) => {
            for n in nodes {
                remap_proof_indices(
                    n,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                );
            }
        }
        ProofRule::DisjunctionElimination {
            disjunction,
            branches,
        } => {
            remap_proof_indices(
                disjunction,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            for b in branches {
                remap_proof_indices(
                    b,
                    old_ambient,
                    old_graph_axioms,
                    kept_assumptions,
                    kept_axioms,
                );
            }
        }
        ProofRule::ImplicationElimination {
            implication: a,
            premise: b,
        }
        | ProofRule::EqualityTransitivity {
            left_equals_middle: a,
            middle_equals_right: b,
        }
        | ProofRule::IntegerOrderAntisymmetry {
            forward: a,
            backward: b,
        }
        | ProofRule::IntegerSubtractOrder {
            difference: a,
            positive: b,
        }
        | ProofRule::IntegerAddOrder {
            sum: a,
            positive: b,
        }
        | ProofRule::IntegerLessOrEqualTransitivity {
            left_less_or_equal_middle: a,
            middle_less_or_equal_right: b,
        }
        | ProofRule::IntegerStrictOrderTransitivity {
            left_to_middle: a,
            middle_to_right: b,
        }
        | ProofRule::IntegerOrderSubstitution {
            relation: a,
            equality: b,
            ..
        } => {
            remap_proof_indices(
                a,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            remap_proof_indices(
                b,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
        ProofRule::IntegerSubtractAntitone {
            smaller,
            larger,
            order,
        } => {
            remap_proof_indices(
                smaller,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            remap_proof_indices(
                larger,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            remap_proof_indices(
                order,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
        ProofRule::IntegerAffineBound {
            root_bound,
            witness,
        } => {
            for idx in &mut witness.definition_axioms {
                map_axiom(idx);
            }
            for idx in witness.literal_axioms.iter_mut().flatten() {
                map_axiom(idx);
            }
            remap_proof_indices(
                root_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
        ProofRule::IntegerExactAddDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        }
        | ProofRule::IntegerExactSubtractDefinitionBound {
            left_bound,
            right_bound,
            definition_axiom,
        } => {
            map_axiom(definition_axiom);
            remap_proof_indices(
                left_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
            remap_proof_indices(
                right_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
        ProofRule::IntegerCastBound {
            root_bound,
            witness,
        } => {
            for idx in &mut witness.definition_axioms {
                map_axiom(idx);
            }
            remap_proof_indices(
                root_bound,
                old_ambient,
                old_graph_axioms,
                kept_assumptions,
                kept_axioms,
            );
        }
    }
}

/// Prune unreferenced ambient assumptions and graph axioms before passing a
/// certificate to the proof kernel, remapping the proof's indices to match.
fn compact_for_verification(hypotheses: &mut Hypotheses, certificate: &mut CertificateEnvelope) {
    let old_ambient = hypotheses.assumptions.len();
    let old_graph_axioms = hypotheses.axioms.len();
    if old_ambient == 0 && old_graph_axioms == 0 {
        return;
    }
    let mut kept_assumptions = Vec::new();
    let mut kept_axioms = Vec::new();
    if !collect_referenced_indices(
        &certificate.proof,
        old_ambient,
        old_graph_axioms,
        &mut kept_assumptions,
        &mut kept_axioms,
    ) {
        return;
    }
    kept_assumptions.sort_unstable();
    kept_assumptions.dedup();
    kept_axioms.sort_unstable();
    kept_axioms.dedup();
    if kept_assumptions.len() == old_ambient && kept_axioms.len() == old_graph_axioms {
        return;
    }
    remap_proof_indices(
        &mut certificate.proof,
        old_ambient,
        old_graph_axioms,
        &kept_assumptions,
        &kept_axioms,
    );
    hypotheses.assumption_rows = kept_assumptions
        .iter()
        .map(|&i| hypotheses.assumption_rows[i])
        .collect();
    hypotheses.assumptions = kept_assumptions
        .iter()
        .map(|&i| hypotheses.assumptions[i].clone())
        .collect();
    hypotheses.axiom_rows = kept_axioms
        .iter()
        .map(|&i| hypotheses.axiom_rows[i])
        .collect();
    hypotheses.axioms = kept_axioms
        .iter()
        .map(|&i| hypotheses.axioms[i].clone())
        .collect();
}

/// Keep the actual program-point dependencies beside the kernel's accepted
/// certificate so a later consumer can reconstruct the same judgment.
///
/// The kernel still checks a compacted copy with unreferenced premises pruned,
/// while the returned `Evidence` keeps the caller's original premise ordinals
/// so `reverify` can replay the saved certificate against the same view.
pub(crate) fn verify(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    hypotheses: Hypotheses,
    certificate: CertificateEnvelope,
) -> Checked<Evidence> {
    let mut compacted_hypotheses = hypotheses.clone();
    let mut compacted_certificate = certificate.clone();
    compact_for_verification(&mut compacted_hypotheses, &mut compacted_certificate);
    let fact = verify_certificate(
        context,
        id,
        obligation,
        &goal,
        &compacted_hypotheses.assumptions,
        &compacted_hypotheses.axioms_for(&goal),
        &compacted_certificate,
    )?;
    Ok(Evidence {
        goal,
        assumptions: hypotheses.assumption_rows,
        axioms: hypotheses.axiom_rows,
        certificate,
        fact,
    })
}

/// Like [`verify`], but retains the compacted premise rows and remapped
/// certificate in the returned `Evidence` so arrival-evidence caches only
/// depend on the premises the proof actually referenced.
fn verify_compacted(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: Proposition,
    mut hypotheses: Hypotheses,
    mut certificate: CertificateEnvelope,
) -> Checked<Evidence> {
    compact_for_verification(&mut hypotheses, &mut certificate);
    let fact = verify_certificate(
        context,
        id,
        obligation,
        &goal,
        &hypotheses.assumptions,
        &hypotheses.axioms_for(&goal),
        &certificate,
    )?;
    Ok(Evidence {
        goal,
        assumptions: hypotheses.assumption_rows,
        axioms: hypotheses.axiom_rows,
        certificate,
        fact,
    })
}

/// The kernel checks the exact goal and independent premises before this
/// certificate can justify a declaration or an executable obligation.
fn verify_certificate(
    context: &PropositionContext,
    id: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    assumptions: &[Proposition],
    axioms: &[Proposition],
    certificate: &CertificateEnvelope,
) -> Checked<AcceptedFact> {
    artifacts::compile_timings::counters::record_kernel_verification();
    verify_obligation(
        context,
        &Obligation {
            id: obligation,
            proposition: goal.clone(),
            class: ObligationClass::Derivable,
        },
        assumptions,
        axioms,
        EvidenceRoute::CertificateDerived(certificate.as_ref()),
    )
    .map_err(|error| {
        unproved(
            id,
            obligation,
            UnprovedCause::KernelRefused,
            format!("kernel {error}"),
        )
    })
}

/// The scalar value an operation defines, if any: a call's result value.
pub(crate) fn operation_result(
    lowered: &TerminalMachine,
    operation: OperationId,
) -> Option<ValueId> {
    lowered
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .find(|candidate| candidate.id == operation)
        .and_then(|found| match &found.result {
            terminal_psi::OperationResult::Scalar(declaration) => Some(declaration.id),
            _ => None,
        })
}

/// `clause` with the result pseudo-value `result` replaced by `value`, in
/// the comparison and connective forms a clause over scalars or mathematical
/// integers has. Any other form is left as it is: it then still names the pseudo-value, which no
/// knowledge row describes, so it is unproved and never wrongly accepted.
fn returned_for_result(clause: &Proposition, result: ValueId, value: ValueId) -> Proposition {
    let term = |term: &ScalarTerm| match term {
        ScalarTerm::Value { id, scalar_type } if *id == result => {
            ScalarTerm::value(value, *scalar_type)
        }
        other => other.clone(),
    };
    let parts = |parts: &[Proposition]| {
        parts
            .iter()
            .map(|part| returned_for_result(part, result, value))
            .collect()
    };
    // An embedded `result` is the returned value embedded: the embedding
    // keeps the carrier, and the two have the same one.
    fn mathematical(term: &IntegerMathTerm, result: ValueId, value: ValueId) -> IntegerMathTerm {
        let mut returned = term.clone();
        match &mut returned {
            IntegerMathTerm::MathValue { value: id, .. } if *id == result => *id = value,
            other => {
                for operand in other.operands_mut() {
                    *operand = mathematical(operand, result, value);
                }
            }
        }
        returned
    }
    let math = |term: &IntegerMathTerm| mathematical(term, result, value);
    match clause {
        Proposition::Equal(left, right) => Proposition::Equal(term(left), term(right)),
        Proposition::LessThan(left, right) => Proposition::LessThan(term(left), term(right)),
        Proposition::LessOrEqual(left, right) => Proposition::LessOrEqual(term(left), term(right)),
        Proposition::IntegerMathEqual(left, right) => {
            Proposition::IntegerMathEqual(math(left), math(right))
        }
        Proposition::IntegerMathLessThan(left, right) => {
            Proposition::IntegerMathLessThan(math(left), math(right))
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            Proposition::IntegerMathLessOrEqual(math(left), math(right))
        }
        Proposition::Conjunction(conjuncts) => Proposition::Conjunction(parts(conjuncts)),
        Proposition::Disjunction(disjuncts) => Proposition::Disjunction(parts(disjuncts)),
        other => other.clone(),
    }
}

/// Build and replay a certificate for a closed contract implication. Callers
/// provide declarations, never hypotheses from source checking. This is the
/// same prover and kernel used for obligations at executable program points.
pub fn derive_contract_obligation(
    site: terminal_check_tables::RefusalSite,
    context: &PropositionContext,
    obligation: ObligationId,
    goal: &Proposition,
    declarations: &[(ValueId, ScalarType)],
    activity: &mut ProofSearchActivity,
) -> Checked<CertificateEnvelope> {
    derive_theorem_obligation(site, context, obligation, goal, declarations, &[], activity)
}

/// The same, over a theorem whose sum subjects are bound to their
/// declarations: its proof may split on their cases, and is checked with
/// those declarations.
pub(crate) fn derive_theorem_obligation(
    site: terminal_check_tables::RefusalSite,
    context: &PropositionContext,
    obligation: ObligationId,
    goal: &Proposition,
    declarations: &[(ValueId, ScalarType)],
    data_subjects: &[proof_admission::DataSubject],
    activity: &mut ProofSearchActivity,
) -> Checked<CertificateEnvelope> {
    let malformed = |detail| Refusal::at(RefusalReason::ForeignIdentity, site, detail);
    context
        .validate(goal)
        .map_err(|_| malformed("contract obligation escapes its formal namespace"))?;
    let mut declarations = declarations.to_vec();
    declarations.sort_unstable_by_key(|(id, _)| *id);
    let values = IdTable::from_rows(
        declarations
            .iter()
            .enumerate()
            .map(|(position, (id, scalar_type))| {
                let position =
                    u32::try_from(position).map_err(|_| "contract formal count exceeds u32")?;
                Ok((
                    *id,
                    terminal_check_tables::values::ValueRow {
                        scalar_type: *scalar_type,
                        origin: terminal_check_tables::values::ValueOrigin::MachineParameter {
                            position,
                        },
                        rigid: None,
                    },
                ))
            })
            .collect::<Result<Vec<_>, &'static str>>()
            .map_err(malformed)?,
    )
    .map_err(|_| malformed("contract formal identities are not a complete dense namespace"))?;
    let mut prover =
        prove::Prover::new(context, &[], &[], &values, activity).over_data(data_subjects);
    let proof = prover.prove(goal).map_err(|detail| {
        if !prover.steps_exhausted() && prover.floor_only() {
            let mut probe_activity = ProofSearchActivity::default();
            let mut probe_prover =
                prove::Prover::new(context, &[], &[], &values, &mut probe_activity)
                    .over_data(data_subjects);
            if let Ok(default_proof) = probe_prover.prove(goal) {
                let accepted = if data_subjects.is_empty() {
                    proof_admission::accept_certificate(context, goal, &[], &[], &default_proof)
                        .is_ok()
                } else {
                    proof_admission::accept_certificate_over_data(
                        context,
                        goal,
                        data_subjects,
                        &default_proof,
                    )
                    .is_ok()
                };
                if accepted {
                    return Refusal {
                        obligation: Some(obligation),
                        ..Refusal::at(
                            RefusalReason::Unproved(UnprovedCause::NoDerivation),
                            site,
                            "requires automation beyond the required automatic discharge floor; \
                             cite a lemma, branch, or strengthen premises",
                        )
                    };
                }
            }
        }
        let cause = if prover.steps_exhausted() {
            UnprovedCause::GoalStepsExhausted {
                limit: prover.step_limit(),
            }
        } else if prover.has_rules_for(goal) {
            UnprovedCause::NoDerivation
        } else {
            UnprovedCause::NoRuleForGoalForm
        };
        Refusal {
            obligation: Some(obligation),
            ..Refusal::at(RefusalReason::Unproved(cause), site, detail)
        }
    })?;
    let certificate = CertificateEnvelope {
        identity: EvidenceIdentity::new(obligation.get())
            .ok_or_else(|| malformed("contract obligation identity is absent"))?,
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof,
    };
    let checked = if data_subjects.is_empty() {
        verify_obligation(
            context,
            &Obligation {
                id: obligation,
                proposition: goal.clone(),
                class: ObligationClass::Derivable,
            },
            &[],
            &[],
            EvidenceRoute::CertificateDerived(certificate.as_ref()),
        )
        .is_ok()
    } else {
        proof_admission::accept_certificate_over_data(
            context,
            goal,
            data_subjects,
            &certificate.proof,
        )
        .is_ok()
    };
    if !checked {
        return Err(Refusal::at(
            RefusalReason::Unproved(UnprovedCause::KernelRefused),
            site,
            "contract implication certificate was refused by the proof kernel",
        ));
    }
    Ok(certificate)
}
