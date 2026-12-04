//! Whole-module obligation discharge orchestration and result structures.
//!
//! `discharge` runs across a lowered module's machines after affine checking:
//! - [`preparation`] builds shared module replays, control-flow graphs and storage models.
//! - [`machine`] checks each prepared machine, populating body and contract facts.
//! - [`substitution`] binds call actuals, result equations and storage/entry goals.
//! - [`goals`] forms obligation goals and dispatches proof/identity/case decisions.
//! - [`knowledge_index`] indexes dominating knowledge and searches certificates.
//! - [`verification`] collects hypotheses, compacts proof indices and verifies with the kernel.

mod goals;
mod knowledge_index;
mod machine;
mod preparation;
mod substitution;
mod verification;

pub(crate) use goals::{
    ArrivalDisposition, ArrivalOutcome, VerifiedArrivalEvidence,
    contains_non_integer_declaration_identity, decide, decide_identity, decide_indexed,
    decide_indexed_with_arrivals, goal, split_mixed_identity_conjunction, unproved_conservation,
};
#[cfg(test)]
pub(crate) use knowledge_index::NarrowedKnowledge;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use knowledge_index::connected;
pub(crate) use knowledge_index::{
    KnowledgeIndex, KnowledgeIndexPool, formed_observation_axioms, search_certificate, unproved,
};
use machine::machine;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use preparation::prepare;
pub(crate) use preparation::{
    FormedMachine, InferenceAnalyses, MachineStructure, MachineStructures, ModuleReplays,
    PreparedMachine, prepare_inhabitation, with_prepared_machine,
};
#[cfg(test)]
pub(crate) use substitution::published;
pub(crate) use substitution::{
    Bindings, CaseAnswer, ErasedTerms, Unbound, at_call_actuals, bound, entry_goal,
    entry_snapshot_conjuncts, erased_actuals, operation_result, position, push_knowledge,
    result_equation, returned_for_result, scalar_actual, scalar_actuals, semantics_refusal,
    storage_conjuncts, substitute, substitute_goal, substitute_observed_premise,
};
pub use verification::derive_contract_obligation;
pub(crate) use verification::{
    Hypotheses, derive_theorem_obligation, hypotheses, verify, verify_certificate,
};

use crate::calls::{content_summaries, entry_inputs, result_summaries, static_contracts};
use crate::control_flow::rankings;
use crate::control_flow::rankings::FiniteIntegerRanking;
use crate::effects::operational;
use crate::obligations::formation::{ReplayScope, prepare_replay};
use crate::obligations::{formation, machine_batch, machine_inputs, minted};
use crate::proofs::{equality, laws, prove};
use crate::reports::branch_warnings;
use crate::storage::{owned_cleanup, places};
use crate::{Carried, ProofSearchActivity};
use arena::IdTable;
use proof_admission::{AcceptedFact, CertificateEnvelope};
use semantic_vocabulary::{
    BlockId, EdgeId, InvocationSite, MachineId, ObligationId, PlaceId, Proposition, ValueId,
};
use substitution::knowledge_proposition;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, Refusal, RefusalReason,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{TerminalMachine, TerminalModule};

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
    /// A conjunction combining typed declaration identities with scalar or
    /// structural clauses proved by the certificate prover.
    MixedConjunction {
        certificates: Vec<Evidence>,
        identities: Vec<equality::Judgment>,
    },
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

#[cfg(any(test, feature = "test-support"))]
impl Discharged {
    pub const fn certificate(&self) -> Option<&Evidence> {
        match self {
            Self::Certificate(evidence) => Some(evidence),
            Self::MixedConjunction { certificates, .. } => match certificates.as_slice() {
                [first, ..] => Some(first),
                [] => None,
            },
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
    #[cfg(any(test, feature = "test-support"))]
    pub weakened_joins: Vec<BlockId>,
    /// Each loan that may not be formed, with what it conflicts with. Its
    /// row's verdict is the `Conflict` refusal.
    pub conflicts: Vec<places::ConflictingLoan>,
    /// Validated order counterexamples for unproved order obligations, rendered
    /// with authored names during diagnostic conclusion.
    pub(crate) counterexamples: Vec<(ObligationId, prove::OrderCounterexample)>,
    /// Prepared warning inputs are consumed only by accepted diagnostics.
    /// They never decide a mandatory obligation or storage/loan judgment.
    pub(crate) branch_warnings: branch_warnings::Deferred,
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

#[cfg(any(test, feature = "test-support"))]
impl MachineDischarge {
    /// The uses of storage that are not established: each is a rejection of
    /// the program by this route, as an `Unproved` obligation is.
    pub fn unestablished(&self) -> impl Iterator<Item = &Refusal> {
        self.uses
            .iter()
            .filter_map(|used| used.verdict.as_ref().err())
    }
}

#[derive(Debug, Default)]
pub struct Discharge {
    pub(crate) inferred_calls: entry_inputs::InferredCalls,
    pub(crate) inferred_results: Vec<(MachineId, u32, terminal_psi::ContractClause)>,
    pub machines: IdTable<MachineId, MachineDischarge>,
}

impl Discharge {
    /// Release proved obligation verdicts, storage/window checks, conflicts and
    /// counterexamples once a closure is accepted and its operation seals have
    /// been extracted. Only deferred branch-warning inputs remain for
    /// `AcceptedAdvisories`.
    pub(crate) fn release_accepted_proofs(&mut self) {
        self.inferred_calls = entry_inputs::InferredCalls::default();
        self.inferred_results = Vec::new();
        for (_, machine) in self.machines.iter_mut() {
            machine.verdicts = IdTable::default();
            machine.uses = Vec::new();
            machine.windows = Vec::new();
            #[cfg(any(test, feature = "test-support"))]
            {
                machine.weakened_joins = Vec::new();
            }
            machine.conflicts = Vec::new();
            machine.counterexamples = Vec::new();
        }
    }

    /// One seal per discharged `OperationSafety` obligation and per discharged
    /// `CollectionRequirement` that owns a Terminal Psi indexing/range
    /// obligation (`terminal_obligation == Some(obligation)`). Publication
    /// saves the seals, with their complete certificates, in the artifact's
    /// operation evidence (`ObligationEvidenceSeal`).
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
            let lowered = terminal_machine(&elaboration.module.machines, machine, machine)?;
            let mut types = IdTable::default();
            for (_, value_row) in tables.values.iter() {
                types.push(value_row.scalar_type);
            }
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
                let (sealed_goal, sealed_certificate) = match row.kind {
                    ObligationKind::OperationSafety { .. } => {
                        (evidence.goal.clone(), evidence.certificate.clone())
                    }
                    ObligationKind::CollectionRequirement { contract, .. } => {
                        let contract_row = terminal_check_tables::row(
                            &tables.collection_contracts,
                            contract,
                            machine,
                            Construct::Obligation(obligation),
                        )?;
                        if contract_row.terminal_obligation != Some(obligation) {
                            continue;
                        }
                        let canonical = canonical_collection_bound(
                            &elaboration.module,
                            lowered,
                            &types,
                            machine,
                            contract_row.site,
                            obligation,
                        )?;
                        let proof =
                            project_proof(&evidence.certificate.proof, &canonical).ok_or_else(
                                || {
                                    refusal(
                                        RefusalReason::ForeignIdentity,
                                        machine,
                                        Construct::Obligation(obligation),
                                        "collection requirement proof does not cover its terminal bound",
                                    )
                                },
                            )?;
                        let mut certificate = evidence.certificate.clone();
                        certificate.proof = proof;
                        (canonical, certificate)
                    }
                    _ => continue,
                };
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
                    sealed_goal.clone(),
                    resolve(&evidence.assumptions)?,
                    formed_observation_axioms(&sealed_goal, resolve(&evidence.axioms)?)
                        .into_owned(),
                    sealed_certificate,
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

/// Derive a kernel-valid proof of `target` from an accepted `node` in O(depth)
/// without repeating proof search, using direct subproof extraction or
/// conjunction elimination/introduction.
fn project_proof(
    node: &proof_admission::ProofNode,
    target: &Proposition,
) -> Option<proof_admission::ProofNode> {
    use proof_admission::{PrimitiveJudgment, ProofNode, ProofRule};
    if node.conclusion == *target {
        return Some(node.clone());
    }
    if *target == Proposition::Truth {
        return Some(ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        });
    }
    if let Proposition::Conjunction(parts) = &node.conclusion {
        if let ProofRule::ConjunctionIntroduction(subproofs) = &node.rule
            && subproofs.len() == parts.len()
        {
            for subproof in subproofs {
                if let Some(found) = project_proof(subproof, target) {
                    return Some(found);
                }
            }
        }
        for (conjunct, part) in parts.iter().enumerate() {
            let eliminated = ProofNode {
                conclusion: part.clone(),
                rule: ProofRule::ConjunctionElimination {
                    conjunction: std::sync::Arc::new(node.clone()),
                    conjunct,
                },
            };
            if let Some(found) = project_proof(&eliminated, target) {
                return Some(found);
            }
        }
    }
    if let Proposition::Conjunction(needed) = target {
        let mut proofs = Vec::with_capacity(needed.len());
        for part in needed {
            proofs.push(project_proof(node, part)?);
        }
        return Some(ProofNode {
            conclusion: target.clone(),
            rule: ProofRule::ConjunctionIntroduction(proofs),
        });
    }
    None
}

/// Reconstruct the canonical Terminal Psi bound goal for a published
/// `CollectionRequirement` seal.
fn canonical_collection_bound(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    types: &IdTable<ValueId, semantic_vocabulary::ScalarType>,
    machine: MachineId,
    site: terminal_check_tables::obligations::ExecutionSite,
    obligation: ObligationId,
) -> Checked<Proposition> {
    use terminal_check_tables::obligations::ExecutionSite;
    let concerns = Construct::Obligation(obligation);
    let foreign = |detail: &str| refusal(RefusalReason::ForeignIdentity, machine, concerns, detail);
    let (projections, preceding) = match site {
        ExecutionSite::Operation(id) => {
            let Some((block, position, operation)) = lowered.blocks.iter().find_map(|block| {
                block
                    .operations
                    .iter()
                    .enumerate()
                    .find(|(_, op)| op.id == id)
                    .map(|(pos, op)| (block, pos, op))
            }) else {
                return Err(foreign("collection requirement names no operation"));
            };
            if let Some((owned, goal)) = terminal_semantics::operation_safety_goal(operation, types)
                .map_err(semantics_refusal(machine, id))?
                && owned == obligation
            {
                return Ok(goal);
            }
            (
                operation.kind.structural_projections(),
                &block.operations[..position],
            )
        }
        ExecutionSite::Block(id) => {
            let Some(block) = lowered.blocks.iter().find(|block| block.id == id) else {
                return Err(foreign("collection requirement names no block"));
            };
            (block.terminator.storage_uses(), block.operations.as_slice())
        }
    };
    let mut found = None;
    for projection in projections {
        if !projection.path.iter().any(|step| {
            step.runtime_index()
                .is_some_and(|(_, owned)| owned == obligation)
        }) {
            continue;
        }
        let Some(root) = lowered.structural_place_type(projection.root) else {
            return Err(foreign("runtime index projection lost its root type"));
        };
        terminal_semantics::visit_runtime_index_goals(
            module.types.structural_types.iter(),
            |id| module.structural_type(id),
            root,
            projection.path,
            types,
            |application| {
                module
                    .scalars
                    .scalar_applications
                    .declaration(application)
                    .and_then(|declaration| declaration.scalar_type())
            },
            |prefix| {
                terminal_semantics::preceding_collection_length(
                    preceding,
                    projection.root,
                    prefix,
                    terminal_semantics::runtime_structural_field(
                        module.types.structural_types.iter(),
                        root,
                        prefix,
                    )
                    .map(|field| field.id),
                )
            },
            |owned, goal| {
                if owned == obligation {
                    found = Some(goal);
                }
            },
        )
        .map_err(|_| foreign("runtime index seal lost its canonical bound"))?;
    }
    found.ok_or_else(|| foreign("collection requirement owns no terminal bound goal"))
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

impl PreparedDischarge<'_> {
    /// Rebind the analyses carried through inference to the settled module,
    /// invalidating only slots whose contracts or citations changed after the
    /// last inference wave.
    pub(crate) fn take_analyses<'m>(
        &mut self,
        module: &'m TerminalModule,
        nominal_calls: &'m [terminal_psi::generic_calls::NominalCallType],
    ) -> InferenceAnalyses<'m> {
        let reusable = self.reusable_analyses.take();
        let invalidated = std::mem::take(&mut self.invalidated_analyses);
        ReplayScope::build_analyses(module, nominal_calls, reusable, &invalidated)
    }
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
    content_summaries::infer(&mut scope)?;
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
                    #[cfg(any(test, feature = "test-support"))]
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
    let module = &elaboration.module;
    let analyses = prepared
        .take_analyses(module, &elaboration.nominal_calls)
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
    pub(crate) formals: IdTable<MachineId, Vec<ValueId>>,
    pub(crate) results: IdTable<MachineId, bool>,
}

impl Unreached {
    pub(crate) fn new(elaboration: &Elaboration) -> Self {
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

    pub(crate) fn set_result(&mut self, machine: MachineId, unreached: bool) -> bool {
        self.results
            .get_mut(machine)
            .is_some_and(|result| std::mem::replace(result, unreached) != unreached)
    }
}

pub(crate) fn refusal(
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

pub(crate) fn terminal_machine(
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

#[cfg(test)]
mod reuse_tests {
    use super::*;

    fn elaborate_program(source: &str) -> Elaboration {
        let mut sources = crate::source_inputs::SourceMap::default();
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x7a; 32]).unwrap();
        let file = sources
            .add_checked_instance(
                "reuse_tests/main.omg".into(),
                source,
                "reuse_tests".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(file, &tokens).unwrap();
        let resolved = crate::resolution::test_support::resolve_complete(
            crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(std::sync::Arc::new(sources)),
                top_level_bindings: Vec::new(),
                retained_base: None,
            },
        )
        .unwrap();
        let typed = crate::typing::lower_symbol_resolved_trees(&resolved).unwrap();
        let entry = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let prepared = crate::prepare_fixture(typed);
        crate::lowering::elaborate(
            prepared.trees(),
            crate::lowering::Compilation {
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[Some(package)],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                calling: None,
                providers: None,
                supplies: &[],
            },
        )
        .unwrap()
    }

    #[test]
    fn inference_passes_preserve_reusable_analyses_through_crash_narrowing_into_verdict() {
        let source = r"
            public data Pair { first: u8; second: u8; }
            machine read_pair(p: @Pair) -> u8 { p.first }
            machine bump(x: u8) -> u8 { x + 1u8 }
            machine fail() -> u8 crashes Trap { crash Trap; }
            machine guarded(p: @Pair, x: u8) -> u8 {
                transition x == 0u8 {
                    true -> fail(),
                    false -> proceed(p, x)
                }
                machine proceed(p: @Pair, x: u8) -> u8 {
                    let value: u8 = read_pair(p);
                    let next: u8 = bump(x);
                    transition next > 1u8 {
                        true -> (value),
                        false -> (0u8)
                    }
                }
            }
            public machine entry(p: @Pair, x: u8) -> u8
            requires x >= 1u8 && x <= 10u8
            {
                guarded(p, x)
            }
        ";
        let mut for_prepare = elaborate_program(source);
        let mut activity = ProofSearchActivity::default();
        let mut prepared = prepare_discharge(&mut for_prepare, &[], None, &mut activity).unwrap();
        assert!(
            prepared.reusable_analyses.is_some(),
            "result, input, and crash inference must carry reusable analyses into discharge"
        );
        let analyses = prepared
            .take_analyses(&for_prepare.module, &for_prepare.nominal_calls)
            .unwrap();
        assert!(prepared.reusable_analyses.is_none());
        drop(analyses);

        let verdict = crate::judge(Ok(elaborate_program(source))).unwrap();
        assert!(
            matches!(verdict, crate::RouteVerdict::Accepted(_)),
            "expected positive twin acceptance, got {verdict:?}"
        );

        let negative = source.replace("requires x >= 1u8 && x <= 10u8", "requires x <= 10u8");
        let rejected = crate::judge(Ok(elaborate_program(&negative))).unwrap();
        assert!(
            !matches!(rejected, crate::RouteVerdict::Accepted(_)),
            "expected negative twin rejection when x == 0 can trigger Trap"
        );
    }
}
