//! Whole-module proof checking and result structures.
//!
//! `discharge` checks a lowered module's machines after affine checking:
//! - [`preparation`] builds shared replays, control-flow graphs, and storage models.
//! - [`machine`] checks each prepared machine and records body and contract facts.
//! - [`substitution`] binds call arguments, result equations, and storage or entry goals.
//! - [`goals`] builds proof goals and routes proof, identity, and case checks.
//! - [`knowledge_index`] indexes dominating facts and searches for certificates.
//! - [`verification`] collects hypotheses, compacts proof indices, and verifies with the kernel.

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

use crate::calls::{entry_inputs, result_summaries, static_contracts};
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

/// Results from the affine check (`verdict::check_affine`) that machine checking reads.
pub(crate) struct VerifiedAffine {
    /// Borrowed names that each machine's verified ownership walk ends, grouped by edge
    /// (only machines that end borrows appear, sorted by machine).
    pub(crate) borrow_ends: Vec<(MachineId, Vec<(EdgeId, PlaceId)>)>,
    /// Each machine's received claims (`minted::ReceivedClaims`), sorted by machine.
    pub(crate) claims: Vec<(MachineId, minted::ReceivedClaims)>,
}

/// Proof evidence the kernel accepted for one check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Evidence {
    /// Goal the kernel checked over this machine's values.
    pub goal: Proposition,
    /// Knowledge rows passed as certificate assumptions, by index.
    pub assumptions: Vec<KnowledgeId>,
    /// Program-point semantic axioms, in certificate order. Verification appends
    /// intrinsic bounds of the consumer's goal after these rows.
    pub axioms: Vec<KnowledgeId>,
    pub certificate: CertificateEnvelope,
    /// Kernel acceptance result, including whether the math core checked the
    /// certificate or refused an unsupported rule family.
    pub fact: AcceptedFact,
}

/// Check against scalar applications in the selected target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetCondition {
    Predicate(terminal_psi::ScalarPredicateCondition),
    Range(terminal_semantics::TargetScalarRange),
}

/// How the checker proved one requirement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Discharged {
    /// Dataflow across all reaching edges proved this nominal membership.
    RetainedMembership,
    /// Typed source `Identity` checked against its mathematical term.
    Identity(equality::Judgment),
    /// The certificate proves the generic equality. The checker verified that
    /// substituting this machine's static arguments yields the concrete goal.
    SpecializedIndex {
        generic: Box<equality::Judgment>,
        goal: semantic_vocabulary::ClauseIdentity,
    },
    /// Conjunction of same-type integer comparisons proved by operand identity.
    Identities(Vec<equality::Judgment>),
    /// Conjunction combining typed declaration identities with scalar or
    /// structural clauses proved by certificates.
    MixedConjunction {
        certificates: Vec<Evidence>,
        identities: Vec<equality::Judgment>,
    },
    /// The result conserves the declared projection of every listed owned entry claim on all normal returns.
    ConservedContent(Vec<semantic_vocabulary::ClaimId>),
    /// Certificate accepted by the kernel.
    Certificate(Evidence),
    /// A `NormalGuarantee` of a theorem over value-indexed data. The theorem's
    /// body is an induction over erased evidence that never runs; the math
    /// signature proves the clause for all formal values and the kernel checks
    /// it (`laws::prove_family`). Callers import this clause by citing the
    /// theorem (`wiki/spec/proofs/contracts.md`, "Citation and induction": "An
    /// ordinary statement call cites a checked theorem. Establish its
    /// `requires` under exact operand substitution before importing its
    /// `ensures`").
    Law(Box<laws::LawJudgment>),
    /// Ground prerequisite still needed in its concrete target closure.
    TargetCondition(Box<TargetCondition>),
    /// A `PublishedGuarantee` whose `NormalGuarantee` on every normal return
    /// edge has a certificate (listed here). Empty when the machine has no
    /// normal return, where the clause holds vacuously.
    EveryExit(Vec<ObligationId>),
    /// A `DataDomain` clause that a store or zero-initialization did not prove,
    /// with the refusal reason: the write opens an invariant window
    /// (`wiki/spec/language/dependent_values.md`, "Invariant windows": "A write
    /// known to preserve the default domain keeps it established. Otherwise the
    /// write opens a window on the place, whose actual new contents remain
    /// available to ordinary flow reasoning. The domain must be proved again at
    /// the next consumption point"). This is neither a refusal nor a proof.
    /// Every consumption point reached while the window is open must prove the
    /// clause and records its verdict in `MachineDischarge::windows` under this
    /// check's ID.
    ///
    /// Zero-initializing storage (`let x: T;`) when zero fails the clause opens
    /// the same window: "Zeroing storage is permitted independently of
    /// establishing a value." and "If zero satisfies the default domain, the
    /// value is zero-constructible. Otherwise the type is gated: construction
    /// or checked qualification must establish the domain before observation."
    Window(Box<Refusal>),
    /// A `DataDomain` clause on a store that writes no storage the clause
    /// reads (`Storage::untouched`): the clause stays true, so the store
    /// neither opens nor closes a window (dependent_values.md: "A write known
    /// to preserve the default domain keeps it established."). Structural check
    /// with no certificate.
    Preserved,
    /// A valid `Loan`: no other loan in the call conflicts with it, and any
    /// reborrow asks for no more access than its parent (`places::loans`).
    /// loans.md: "Loan descent, access attenuation, temporal containment and
    /// restoration are resource judgments. Logical facts cannot create,
    /// amplify, transfer, extend, return, consume or duplicate authority."
    /// Structural check with no certificate; the loan ends when its call returns.
    Lent,
    /// Canonical finite integer relation and its authenticated private bindings.
    /// Each internal edge comparison has its own kernel certificate; no `Truth`
    /// proposition stands in for well-foundedness.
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
            Self::SpecializedIndex { .. }
            | Self::Identity(_)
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

/// Consumption point reached by an open invariant window, and whether the
/// clause was re-proved there. dependent_values.md: "The domain must be proved
/// again at the next consumption point" and "An unclosed window rejects with
/// both the opening write or storage cast and the failing consumption point."
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowUse {
    /// The `DataDomain` check left unproved by the opening write
    /// (`Discharged::Window`); identifies both the window and its certificate.
    pub opened_by: ObligationId,
    /// Consumption site: the operation, or the terminator's edge or block.
    pub at: Construct,
    /// Kernel verdict on the clause for the place's contents at this use.
    /// `Err(Unproved)` if a store opened the window, or `Err(Unestablished)`
    /// if zero-initialization did; either rejects the program.
    pub verdict: Checked<Evidence>,
}

/// Operation or terminator that reads storage, and whether that storage is
/// initialized there. This structural check has no obligation row, so its
/// verdicts sit beside the proof checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StorageUse {
    /// The operation, or for a terminator its edge.
    pub at: Construct,
    /// `Err(Unestablished)` if any path reaches the read with an uninitialized
    /// scalar leaf; rejects the program.
    pub verdict: Checked<()>,
}

/// Checking result for one machine.
#[derive(Debug)]
pub struct MachineDischarge {
    /// One verdict per proof check, indexed by `ObligationId`.
    pub verdicts: IdTable<ObligationId, Checked<Discharged>>,
    /// One verdict per storage read, in block and operation order (terminator last).
    pub uses: Vec<StorageUse>,
    /// One verdict per consumption point reached by an open invariant window,
    /// in block and operation order.
    pub windows: Vec<WindowUse>,
    /// Joins where some arrival could not prove the inferred predicate. Those
    /// joins drop inferred facts while keeping any declared predicate (`joins`).
    #[cfg(any(test, feature = "test-support"))]
    pub weakened_joins: Vec<BlockId>,
    /// Conflicting loans and what each conflicts with (their verdicts are `Conflict`).
    pub conflicts: Vec<places::ConflictingLoan>,
    /// Validated order counterexamples for unproved order checks, formatted
    /// with source names during diagnostic rendering.
    pub(crate) counterexamples: Vec<(ObligationId, prove::OrderCounterexample)>,
    /// Deferred warning inputs used only for accepted diagnostics; they never
    /// affect mandatory proofs or storage/loan checks.
    pub(crate) branch_warnings: branch_warnings::Deferred,
}

/// Authored transition arm whose condition contradicts consistent incoming
/// facts (`wiki/spec/language/state_contracts.md`, "Unreachable branches": "A
/// checked contradiction between valid premises can establish that a
/// particular arrival is impossible", and "issue an unreachable-branch warning
/// when an authored branch contradicts its machine's entry contract or
/// established source facts"). `premises` lists the facts cited by the
/// refutation in authored order (excluding the branch condition itself); it
/// need not be minimal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImpossibleArm {
    pub block: BlockId,
    pub premises: Vec<Justification>,
}

#[cfg(any(test, feature = "test-support"))]
impl MachineDischarge {
    /// Uninitialized storage reads; each rejects the program, like an `Unproved` check.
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
    /// Frees proof verdicts, storage/window checks, conflicts, and
    /// counterexamples after acceptance and seal extraction. Keeps only
    /// deferred branch-warning inputs for `AcceptedAdvisories`.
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

    /// Returns one seal per proved `OperationSafety` check and per proved
    /// `CollectionRequirement` that owns a Terminal Psi indexing/range check
    /// (`terminal_obligation == Some(obligation)`). Publication saves these
    /// seals with their full certificates in `ObligationEvidenceSeal`.
    pub fn operation_seals(
        &self,
        elaboration: &Elaboration,
    ) -> Checked<Vec<ObligationEvidenceSeal>> {
        enum SealWork<'a> {
            OperationSafety {
                machine: MachineId,
                tables: &'a MachineTables,
                obligation: ObligationId,
                evidence: &'a Evidence,
            },
            CollectionRequirement {
                machine: MachineId,
                tables: &'a MachineTables,
                lowered: &'a TerminalMachine,
                obligation: ObligationId,
                site: terminal_check_tables::obligations::ExecutionSite,
                evidence: &'a Evidence,
            },
        }

        let mut work = Vec::new();
        for (machine, result) in self.machines.iter() {
            let tables = terminal_check_tables::row(
                &elaboration.tables.machines,
                machine,
                machine,
                Construct::Machine,
            )?;
            let lowered = terminal_machine(&elaboration.module.machines, machine, machine)?;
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
                match row.kind {
                    ObligationKind::OperationSafety { .. } => {
                        work.push(SealWork::OperationSafety {
                            machine,
                            tables,
                            obligation,
                            evidence,
                        });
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
                        work.push(SealWork::CollectionRequirement {
                            machine,
                            tables,
                            lowered,
                            obligation,
                            site: contract_row.site,
                            evidence,
                        });
                    }
                    _ => continue,
                }
            }
        }

        let build_seal = |item: SealWork<'_>| -> Checked<ObligationEvidenceSeal> {
            let (machine, tables, obligation, evidence, sealed_goal, sealed_certificate) =
                match item {
                    SealWork::OperationSafety {
                        machine,
                        tables,
                        obligation,
                        evidence,
                    } => (
                        machine,
                        tables,
                        obligation,
                        evidence,
                        evidence.goal.clone(),
                        evidence.certificate.clone(),
                    ),
                    SealWork::CollectionRequirement {
                        machine,
                        tables,
                        lowered,
                        obligation,
                        site,
                        evidence,
                    } => {
                        let mut types = IdTable::default();
                        for (_, value_row) in tables.values.iter() {
                            types.push(value_row.scalar_type);
                        }
                        let canonical = canonical_collection_bound(
                            &elaboration.module,
                            lowered,
                            &types,
                            machine,
                            site,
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
                        (
                            machine,
                            tables,
                            obligation,
                            evidence,
                            canonical,
                            certificate,
                        )
                    }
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
            ObligationEvidenceSeal::seal(
                machine,
                obligation,
                sealed_goal.clone(),
                resolve(&evidence.assumptions)?,
                formed_observation_axioms(&sealed_goal, resolve(&evidence.axioms)?).into_owned(),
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
            })
        };

        if worker_budget::current_workers() > 1 && work.len() >= 4 {
            use rayon::prelude::*;
            work.into_par_iter().map(build_seal).collect()
        } else {
            work.into_iter().map(build_seal).collect()
        }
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

/// Checks every machine's proof requirements and fills each machine's
/// `knowledge` table. Top-level errors indicate module-level problems
/// (unresolved ID, pre-populated knowledge); individual proof failures appear
/// in the machine's verdicts. Branch conditions, dispatch bindings, and value
/// relations act as ordinary premises.
pub fn discharge(
    elaboration: &mut Elaboration,
    activity: &mut ProofSearchActivity,
) -> Checked<Discharge> {
    discharge_inner(elaboration, &[], &[], activity)
}

/// Like `discharge`, but reuses certificates from `carried` for machines that
/// stage 04 specialized from an already-proved generic check form. The kernel
/// verifies each carried certificate against the specialized goal and
/// hypotheses without re-running proof search (generics.md, "Static type
/// equality"). Any requirement without an accepted carried certificate falls
/// back to ordinary checking, so carrying never changes the verdict.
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
    /// Rebinds analyses from inference to the finalized module, invalidating
    /// only slots whose contracts or citations changed after the last wave.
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
    crate::static_contracts::forward_binder_suppliers(elaboration);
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
    // Infer results before inputs so a caller can pass helper return facts
    // into the next private helper's inferred preconditions. Run result
    // summaries again after inputs so helpers without `requires` pick up
    // clauses enabled by their inferred preconditions (duplicates are skipped).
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
    // Replay shared callees once across the module. Verify `analyses` belongs
    // to this exact module so we never mix answers from another module's bodies.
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
            // A requirement has no body, so each implementation proves its
            // guarantees. Refuse them here rather than leaving them vacuously valid.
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
            let call_witnesses = unreached.call_witnesses(lowered, tables);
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
                &call_witnesses,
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

/// Values without a defining operation in this machine that represent results
/// outside integer proof reach (`prove::reach`): formals whose inferred
/// precondition came from an unreached caller argument, and return values of
/// private helpers that return unreached values. Unproved goals depending on
/// them report `Incomplete` instead of rejecting.
///
/// Only inferred conditions propagate this across calls. Written contracts
/// stay the program's own claim: unestablished arrivals or returns fail where
/// the operation occurs, and callers needing more than the contract are rejected.
pub(crate) struct Unreached {
    pub(crate) formals: IdTable<MachineId, Vec<ValueId>>,
    pub(crate) results: IdTable<MachineId, bool>,
    pub(crate) witnesses: IdTable<MachineId, Vec<prove::ResultWitness>>,
}

impl Unreached {
    pub(crate) fn new(elaboration: &Elaboration) -> Self {
        Self {
            formals: elaboration.tables.machines.map(|_, _| Vec::new()),
            results: elaboration.tables.machines.map(|_, _| false),
            witnesses: elaboration.tables.machines.map(|_, _| Vec::new()),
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

    /// Direct scalar calls inside `lowered` whose callees have proved concrete
    /// `(arguments -> result)` witnesses.
    pub(crate) fn call_witnesses(
        &self,
        lowered: &TerminalMachine,
        tables: &MachineTables,
    ) -> Vec<prove::CallResultWitness> {
        let mut out = Vec::new();
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
                && let Some(witnesses) = self.witnesses.get(callee)
                && !witnesses.is_empty()
                && let InvocationSite::Operation(operation) = call.site
                && let Some(result) = operation_result(lowered, operation)
            {
                let actuals = crate::scalar_actuals(&call.actuals);
                out.push(prove::CallResultWitness {
                    result,
                    actuals,
                    witnesses: witnesses.clone(),
                });
            }
        }
        out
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

    pub(crate) fn set_witnesses(
        &mut self,
        machine: MachineId,
        witnesses: Vec<prove::ResultWitness>,
    ) {
        if let Some(slot) = self.witnesses.get_mut(machine) {
            *slot = witnesses;
        }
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
