#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Stage 06 is the compiler's single checking verdict: we discharge every proof,
// ownership, reach, and termination obligation minted by lowering
// (`05_prepared-typed-trees-to-lowered-program`) and issue a `CheckedPublication`
// only when the whole compilation passes.
//
// Read the stage top-down:
// - `publication`: single production entry (`judge_publication`), optional
//   post-check Psi optimization replay, and advisory packaging.
// - `verdict`: whole-compilation checking (affine ownership, closure, generic
//   forms, conformance witnesses, and publication seals).
// - `discharge`: per-module obligation discharge (`preparation`, `machine`,
//   `substitution`, `goals`, `knowledge_index`, `verification`).
// - Domain subsystems: `calls`, `control_flow`, `effects`, `obligations`,
//   `proofs`, `storage`, and `reports`.
//
// Per machine, discharge does five things (`wiki/drafts/designs/check_on_lowered_form.md`,
// "Route one"; `wiki/drafts/designs/stage_trust.md`, rule 2):
// - Verifies that the lowered form minted every obligation it owes at the point
//   that owes it (`obligations::minted`).
// - Populates dominating `knowledge` from the lowered form alone (entry clauses,
//   operation result equations, field reads, established data clauses, and callee
//   guarantees).
// - Judges initialization and invariant windows (`storage::places`), refusing
//   unestablished reads and unclosed windows structurally.
// - States each obligation's goal over Terminal values (`discharge::substitution`,
//   `discharge::goals`).
// - Passes dominating hypotheses to the prover (`proofs::prove`) and asks the
//   proof kernel (`discharge::verification`) to decide the proof evidence.

// Scope boundary: this crate judges only the lowered Terminal Psi form handed
// across the Stage 05 translation cliff. Production code never reads frontend
// syntax or typed tables (the `#[cfg(test)]` helpers below run Stages 02-05
// only to construct unit-test fixtures), and target lowering or code emission
// lives downstream in `psi-to-code`.

// Crate-wide aliases for sibling stages and the shared test fixtures.
#[cfg(test)]
use prepared_typed_trees_to_lowered_program as lowering;
#[cfg(test)]
use source_lexer as lexing;
#[cfg(test)]
use source_parser as parsing;
#[cfg(test)]
use source_symbol_table::source_inputs;
#[cfg(test)]
use symbol_resolved_trees_to_typed_trees as typing;
#[cfg(test)]
use syntax_trees_to_symbol_resolved_trees as resolution;
#[cfg(test)]
use typed_trees_to_prepared_typed_trees as preparation;
#[cfg(test)]
#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

#[cfg(test)]
pub(crate) mod test_pipeline;

/// Source-free `CompilationForPublication` wrapper over a single side-table
/// `Elaboration` for Stage 06 unit tests.
#[cfg(test)]
pub(crate) struct SideTableTestCompilation {
    program: terminal_check_tables::TerminalCompilation,
}

#[cfg(test)]
impl SideTableTestCompilation {
    pub(crate) fn from_elaboration(elaboration: Elaboration) -> Self {
        let prepared = terminal_check_tables::compilation::PreparedCompilation {
            root_purpose: terminal_check_tables::RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        };
        Self {
            program: terminal_check_tables::TerminalCompilation::Prepared(prepared),
        }
    }

    pub(crate) fn into_program(self) -> terminal_check_tables::TerminalCompilation {
        self.program
    }
}

#[cfg(test)]
impl terminal_check_tables::compilation::CompilationForPublication for SideTableTestCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (terminal_check_tables::TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Lowers a parsed `ResolutionRequest` through the additive side-table pipeline
/// (`Stages 02 -> 03 -> 04 -> 05`) directly into a Terminal Psi [`Elaboration`],
/// dropping all frontend tables at the Stage 05 translation cliff.
#[cfg(test)]
pub(crate) fn lower_request_via_side_tables(
    request: resolution::ResolutionRequest,
) -> Result<Elaboration, Vec<diagnostics::Diagnostic>> {
    let resolved_program = resolution::resolve_to_side_table(request);
    if !resolved_program.is_ok() {
        return Err(resolved_program
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                diagnostics::Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }
    let typed_program = typing::type_resolved_syntax_program(resolved_program);
    if !typed_program.is_ok() {
        return Err(typed_program
            .refusals()
            .iter()
            .map(|refusal| {
                diagnostics::Diagnostic::error(format!(
                    "side-table typing refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }
    let prepared = preparation::prepare_syntax_side_table(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
    );
    if !prepared.is_ok() {
        return Err(prepared
            .refusals()
            .iter()
            .map(|refusal| {
                diagnostics::Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect());
    }
    lowering::lower_from_side_tables(lowering::SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization: None,
    })
    .map_err(|refusal| {
        vec![diagnostics::Diagnostic::error(format!(
            "side-table lowering refused ({:?})",
            refusal.reason
        ))]
    })
}

// Stage orchestration: publication (single entry) -> verdict -> discharge.
#[path = "discharge/discharge.rs"]
mod discharge;
#[path = "publication/publication.rs"]
mod publication;
#[path = "verdict/verdict.rs"]
mod verdict;

mod calls {
    pub(crate) mod call_contracts;
    pub(crate) mod callable_arrivals;
    pub(crate) mod external_providers;
    pub(crate) mod nominal_calls;
    pub(crate) mod refinement;
    #[path = "static_contracts/static_contracts.rs"]
    pub(crate) mod static_contracts;
}
mod effects {
    pub(crate) mod ceilings;
    pub(crate) mod crashes;
    pub(crate) mod fx_control;
    pub(crate) mod gs_regime;
    pub(crate) mod operational;
    pub(crate) mod static_reach;
}
mod control_flow {
    pub(crate) mod arrivals;
    pub(crate) mod csr_scc;
    #[path = "graph/graph.rs"]
    pub(crate) mod graph;
    #[path = "joins/joins.rs"]
    pub(crate) mod joins;
    pub(crate) mod rankings;
    pub(crate) mod sync_termination;
}
mod proofs {
    pub(crate) mod conjuncts;
    #[path = "equality/equality.rs"]
    pub(crate) mod equality;
    #[path = "known/known.rs"]
    pub(crate) mod known;
    #[path = "laws/laws.rs"]
    pub(crate) mod laws;
    pub(crate) mod membership_tests;
    #[path = "prove/prove.rs"]
    pub(crate) mod prove;
    pub(crate) mod reuse;
    pub(crate) mod theorems;
}
mod storage {
    pub(crate) mod generic_storage;
    pub(crate) mod owned_cleanup;
    #[path = "places/places.rs"]
    pub(crate) mod places;
}
mod obligations {
    #[path = "formation/formation.rs"]
    pub(crate) mod formation;
    pub(crate) mod machine_batch;
    pub(crate) mod machine_inputs;
    pub(crate) mod minted;
}
mod reports {
    pub(crate) mod branch_warnings;
    pub(crate) mod describe;
    #[cfg(feature = "publication-profile")]
    pub(crate) mod profile;
    pub(crate) mod slow_check;
}

use calls::{
    call_contracts, callable_arrivals, external_providers, nominal_calls, refinement,
    static_contracts,
};
use control_flow::{arrivals, graph, rankings};
use effects::{ceilings, static_reach};
use graph::Graph;
use obligations::{formation, minted};
use proofs::{equality, known, laws, prove, reuse, theorems};
use reports::describe;
use semantic_vocabulary::MachineId;
use storage::{generic_storage, owned_cleanup, places};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason,
};

// Internal crate-root re-exports for sibling modules inside Stage 06.
#[cfg(test)]
pub(crate) use discharge::formed_observation_axioms;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use discharge::goal;
pub(crate) use discharge::{
    ArrivalDisposition, ArrivalOutcome, Bindings, CallClauseMode, CaseAnswer, ElaborationView,
    FormedMachine, Hypotheses, InferenceAnalyses, KnowledgeIndex, KnowledgeIndexPool,
    MachineStructure, MachineStructures, ModuleCheckContext, PassOneDischargeReuse,
    PassOneMachineReuse, PassOneSnapshots, Unbound, VerifiedAffine, VerifiedArrivalEvidence,
    at_call_actuals, decide_identity, decide_indexed_with_arrivals, derive_theorem_obligation,
    entry_goal, entry_snapshot_conjuncts, erased_actuals, finish_discharge_with_reuse, hypotheses,
    operation_result, position, prepare_discharge_collecting, publish_rankings, push_knowledge,
    refusal, result_equation, scalar_actual, scalar_actuals, search_proof_evidence,
    semantics_refusal, storage_conjuncts, substitute, substitute_goal, substitute_observed_premise,
    terminal_machine, unproved, unproved_conservation, verify, verify_proof_evidence,
};
#[cfg(any(test, feature = "test-support"))]
pub(crate) use discharge::{NarrowedKnowledge, connected, prepare};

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
    pub index_expansion_terms: usize, // Always >= 1; clamped in `with_index_expansion_terms`.
    pub automatic_discharge: AutomaticDischargeMode, // Controls whether beyond-floor automation may run.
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

/// Controls opt-in Stage 06 -> Stage 07 semantic fact boundary accounting.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum FactAccountingMode {
    /// Default compilation: collects no fact accounting rows and pays zero
    /// accounting overhead.
    #[default]
    Disabled,
    /// Opt-in boundary accounting: records accepted Stage 06 facts before proof
    /// trees are released so Stage 07 can verify them against the published
    /// artifact.
    AccountPublicationBoundary,
}

impl FactAccountingMode {
    pub const fn accounts_boundary(self) -> bool {
        matches!(self, Self::AccountPublicationBoundary)
    }
}

// Single production entry and publication outputs.
pub use publication::{
    AcceptedAdvisories, CheckedPublication, ModularReuseDecision, PriorProofRequest,
    PriorProofReuseStats, PriorVerifiedProofSet, PublicationRejection, VerifiedBuildPreludes,
    judge_publication, judge_publication_with_fact_accounting, judge_publication_with_retry_info,
    judge_publication_with_retry_info_eager_advisories, judge_publication_with_verified_prelude,
};
pub use reports::slow_check::with_slow_check_timings;

// Internal checking items exposed only for unit and integration tests.
#[cfg(any(test, feature = "test-support"))]
pub use discharge::{
    Discharge, Discharged, Evidence, ImpossibleArm, MachineDischarge, MixedConjunction,
    SpecializedIndex, StorageUse, TargetCondition, WindowUse, derive_contract_obligation,
    discharge, discharge_carrying,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use discharge::{
    Discharge, Discharged, Evidence, ImpossibleArm, MachineDischarge, MixedConjunction,
    SpecializedIndex, StorageUse, TargetCondition, derive_contract_obligation, discharge,
};

#[cfg(any(test, feature = "test-support"))]
pub use formation::{ContractCheckingScope, prepare_contract_checking};

#[cfg(any(test, feature = "test-support"))]
pub use places::{ConflictingLoan, LoanConflict};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use places::{ConflictingLoan, LoanConflict};

#[cfg(any(test, feature = "test-support"))]
pub use prove::ProofSearchActivity;
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use prove::ProofSearchActivity;

#[cfg(any(test, feature = "test-support"))]
pub use rankings::FiniteIntegerRanking;

#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use refinement::finalize_callable_refinements;
#[cfg(any(test, feature = "test-support"))]
pub use refinement::{finalize_callable_refinements, prove_callable_refinement};

#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use reuse::{Carried, CarriedForm, Selection};
#[cfg(any(test, feature = "test-support"))]
pub use reuse::{
    Carried, CarriedForm, Selection, reverify, reverify_at_call, reverify_specialization,
};

#[cfg(any(test, feature = "test-support"))]
pub use terminal_check_tables::compilation::{CallableFormationDefect, CallableFormationFailure};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use terminal_check_tables::compilation::{
    CallableFormationDefect, CallableFormationFailure,
};

#[cfg(any(test, feature = "test-support"))]
pub use verdict::{
    AcceptedClosure, CompilationRefusal, ConflictingUse, ConsumptionSite, ExceededReach,
    ObligationSource, PublicationError, RoutePublication, RouteVerdict, RuleViolation,
    UnestablishedUse, UnprovedObligation, judge, judge_compilation, judge_compilation_with_policy,
};
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) use verdict::{ObligationSource, UnprovedObligation};

pub(crate) fn is_generated_accessor_boundary(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    module.access.access_view_plans.iter().any(|plan| {
        plan.fields.iter().any(|field| {
            field
                .operations
                .iter()
                .any(|operation| operation.boundary == boundary)
        })
    })
}

pub(crate) fn boundary_envelope_or_generated(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&terminal_psi::TerminalCallableEnvelope> {
    // Compiler-generated access-view operations have no user-authored callable
    // row in `execution.callables`, so we synthesize a shared pure, terminating
    // envelope when `boundary` belongs to an access-view plan.
    static GENERATED_ACCESSOR_ENVELOPE: terminal_psi::TerminalCallableEnvelope =
        terminal_psi::TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
    module
        .execution
        .callables
        .boundary_envelope(boundary)
        .or_else(|| {
            is_generated_accessor_boundary(module, boundary).then_some(&GENERATED_ACCESSOR_ENVELOPE)
        })
}

/// Pre-build and kernel-verify the static integer proof prefix (`Core` through
/// `Div`) on an idle worker so parallel discharge workers do not block on first
/// demand.
pub fn warm_integer_proof_prefix() {
    let _ = mathematical_kernel::arithmetic::CheckedIntegerPrefix::get(
        mathematical_kernel::arithmetic::IntegerTheoryTier::Div,
    );
}

#[cfg(test)]
mod tests;
