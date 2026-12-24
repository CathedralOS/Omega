#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Target lowering (native stage 04) reads the abstract program through
// `PsiOptimizationUnit`: the plan's blocks and operations plus the scalar
// definitions and uses, control-flow edges, work settlements, effect links,
// and ownership events we derive from them once during construction. Each
// unit carries two kinds of data:
//
// 1. The executable graph and its derived dataflow (`functions`,
//    `root_service_reach`), sealed under an `OptimizationUnitIdentity`.
// 2. Custody attached once from the verified Terminal module
//    (`structural_types`, `structural_domains`, `services`,
//    `accepted_obligation_facts`, `runtime_evidence`).
//
// `OptimizedAbstractProgram` pairs that unit with the unchanged
// `AbstractOperationPlan` and the selections and per-pass budget that later
// stages bind to (`OptimizedAbstractProgram::unoptimized` in `unoptimized`).

// This crate owns the read-only unit representation and its canonical
// identity, not abstract-operation rewriting. Target lowering consumes the
// unit as constructed; we do not mutate the function graph here outside the
// one-time module-context attachment in `proof`.

// `reconstruct_psi_optimization_unit_seed` in `construction` seeds the unit
// and `proof` attaches the verified module context and accepted obligation
// facts. The sibling `optimization-unit-semantics` crate answers descriptor,
// reference, and callable-value queries over it. The archived native
// abstract-operations optimizer (with its rewrite candidates, ledger,
// ownership frontiers, and pre-physical manifest) lives in Git history.

use std::sync::Arc;

use abstract_operations::{
    AbstractFunction, AbstractFunctionResult, AbstractOperation, AbstractOperationPlan,
    ValueBinding,
};
use optimization_core::{
    AcceptedObligationFactIdentity, OptimizationSelections, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use semantic_vocabulary::{
    BlockId, ClaimId, EdgeId, IntegerValue, MachineId, ObligationId, OperationId, PlaceId,
    ScalarType, ServiceId, StructuralPlaceKind, StructuralTypeId, ValueId, WorkScheduleIdentity,
};
use terminal_psi::{
    BoundaryMachineDeclaration, ContentEntryClaim, EntryClaim, EvidenceContractLane,
    MachineContract, ProviderCandidateConformance, ServiceDeclaration, StructuralDomainDeclaration,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, TerminalAffineCleanupAction,
    TerminalPsiIdentity, TerminalRootServiceReach,
};

mod construction;
mod dominance;
mod graph;
#[path = "identity/identity.rs"]
mod identity;
mod proof;
mod structural_places;
mod unoptimized;

pub use construction::{
    OptimizationUnitBuildError, operation_definition, operation_uses,
    reconstruct_psi_optimization_function_seed, reconstruct_psi_optimization_function_seed_taking,
    reconstruct_psi_optimization_unit_seed, reconstruct_psi_optimization_unit_with_inputs,
    reconstruct_psi_optimization_unit_with_inputs_and_context,
    reconstruct_psi_optimization_unit_with_inputs_and_context_taking,
    refresh_functions_after_abstract_inlining, refresh_functions_after_abstract_inlining_taking,
    restore_plan_blocks, take_plan_blocks_for_inlining,
};
pub(crate) use dominance::DominatorSets;
pub(crate) use graph::ValueUse;
pub use graph::{
    EffectLink, InlineList, OptimizationBlock, OptimizationEdge, OptimizationFact,
    OptimizationNode, OwnershipEvent, PsiOptimizationFunction, PsiProvenance, ValueDefinition,
    ValueDefinitionSite, WorkSettlement,
};
pub(crate) use identity::recompute_psi_optimization_unit_identity;
pub(crate) use proof::RuntimeEvidenceCatalog;
pub use proof::{
    AcceptedObligationFact, AcceptedObligationFactIndexError, AcceptedObligationOwner,
    SourceCheckedScalarReceiving, attach_accepted_obligation_facts, attach_verified_module_context,
    validate_runtime_evidence_context,
};
pub use structural_places::{
    Establishment, Position, declared_structural_type, dominators, field_evidence,
    observed_field_declaration, shape,
};
pub use unoptimized::UnoptimizedAbstractProgramError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PsiOptimizationUnit {
    // Sealed identities and Stage 02 lowering inputs:
    pub identity: OptimizationUnitIdentity, // Recomputed whenever module context or accepted facts are attached.
    pub psi: TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    lowering_target: Option<Arc<str>>, // Target triple string when constructed with target-specific lowering inputs.
    scope_provider_closure: Option<[u8; 32]>, // Digest of the selected provider closure when native scope narrowing ran.
    scalar_values_digest: Option<[u8; 32]>, // Digest of admitted scalar values when target lowering narrows them.
    pub entry: MachineId,
    // Module custody attached from the verified Terminal module:
    pub structural_types: abstract_operations::StructuralTypeCatalog, // Retained after the full Terminal module is discarded.
    pub structural_domains: Arc<[StructuralDomainDeclaration]>, // Empty on bare lowering seeds; attached before rewrites run.
    pub services: Arc<[ServiceDeclaration]>, // Complete boundary-service hierarchy for call reach and effect replay.
    pub root_service_reach: TerminalRootServiceReach, // Current-revision closure of services executable from `entry`.
    pub boundary_machines: Vec<BoundaryMachineDeclaration>,
    pub provider_candidates: Vec<ProviderCandidateConformance>,
    pub callables: terminal_psi::TerminalCallableCatalog,
    pub accepted_obligation_facts: Vec<AcceptedObligationFact>, // Sorted strictly by `(machine, owner, obligation)` once attached.
    pub identities: terminal_psi::TerminalIdentityTable, // Sealed module table that every `TerminalIdentityIndex` resolves against.
    pub runtime_evidence: Option<Arc<RuntimeEvidenceCatalog>>, // Present on all verified units; `None` only on bare seeds.
    // Executable graph:
    pub functions: OptimizationFunctions, // Sorted by `MachineId`; dense 1-based fast path with binary-search fallback.
}

/// The function graph and the digest of the plan that produced it travel together.
/// Readers can inspect the graph. Only module-context attachment can edit its
/// copied declarations after construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OptimizationFunctions {
    rows: Vec<PsiOptimizationFunction>, // Ordered by ascending `MachineId`.
    row_digests: Box<[[u8; 32]]>, // Per-function canonical digests aligned with `rows` for incremental updates.
    digest: [u8; 32], // Root digest over `row_digests`; reused when recomputing unit identity.
}

impl OptimizationFunctions {
    /// Unwraps the owned function rows so callers can consume or drop them in
    /// parallel instead of auto-derefing `into_par_iter()` to a shared slice.
    pub fn into_rows(self) -> Vec<PsiOptimizationFunction> {
        self.rows
    }
}

impl std::ops::Deref for OptimizationFunctions {
    type Target = [PsiOptimizationFunction];

    fn deref(&self) -> &Self::Target {
        &self.rows
    }
}

impl<'a> IntoIterator for &'a OptimizationFunctions {
    type Item = &'a PsiOptimizationFunction;
    type IntoIter = std::slice::Iter<'a, PsiOptimizationFunction>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

impl PsiOptimizationUnit {
    pub fn function(&self, machine: MachineId) -> Option<&PsiOptimizationFunction> {
        self.function_index(machine)
            .map(|index| &self.functions[index])
    }

    pub fn function_index(&self, machine: MachineId) -> Option<usize> {
        if let Some(index) = (machine.get() as usize).checked_sub(1)
            && self
                .functions
                .get(index)
                .is_some_and(|function| function.machine == machine)
        {
            return Some(index);
        }
        self.functions
            .binary_search_by_key(&machine, |function| function.machine)
            .ok()
    }

    pub fn boundary_machine(
        &self,
        id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&BoundaryMachineDeclaration> {
        if let Some(index) = (id.get() as usize).checked_sub(1)
            && let Some(declaration) = self.boundary_machines.get(index)
            && declaration.id == id
        {
            return Some(declaration);
        }
        self.boundary_machines
            .iter()
            .find(|declaration| declaration.id == id)
    }

    pub fn blocks(&self) -> impl Iterator<Item = &OptimizationBlock> + '_ {
        self.functions.iter().flat_map(|function| &function.blocks)
    }

    pub fn block_nodes(&self) -> impl Iterator<Item = &OptimizationNode> + '_ {
        self.functions
            .iter()
            .flat_map(|function| function.block_nodes())
    }
}

/// The unchanged plan, the unit target lowering reads, and the selections and
/// per-pass budget it was lowered under. Later stages compare the unit
/// identity, the selection identity and the budget directly.
#[derive(Debug)]
pub struct OptimizedAbstractProgram {
    pub plan: Arc<AbstractOperationPlan>,
    pub unit: PsiOptimizationUnit,
    pub selections: OptimizationSelections,
    pub budget_per_pass: OptimizationWorkBudget,
}

impl OptimizedAbstractProgram {
    pub fn plan(&self) -> &AbstractOperationPlan {
        &self.plan
    }

    pub const fn unit(&self) -> &PsiOptimizationUnit {
        &self.unit
    }

    pub const fn selections(&self) -> &OptimizationSelections {
        &self.selections
    }

    pub const fn budget_per_pass(&self) -> OptimizationWorkBudget {
        self.budget_per_pass
    }
}

pub(crate) use semantic_vocabulary::identity_encoding::encode_scalar_type;
