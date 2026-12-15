#![forbid(unsafe_code)]

/*
Abstract operations describe the executable program consumed by Omega's optimizer
and target lowering. Terminal Psi is the portable semantic product, in memory as
well as on the wire; serializing it is not what creates this boundary.

Lowering extracts the admitted execution closure, erases mathematical arguments,
normalizes scalar operations and makes runtime storage and cleanup explicit.
Blocks own their operation sequences and edge transfers. The optimizer derives
SSA definitions, uses, effects and rewrite facts from these same blocks rather
than reconstructing another partition of a flat instruction stream.

The operation vocabulary remains target-neutral. Native admission can already
close layout and lifecycle choices and select the execution closure; physical
ABI placements, register classes and instruction encodings belong to later forms.
Retained contracts and semantic identities preserve the relationship with the
authorized Psi product; neither copied evidence nor these data records grant
execution authority.
*/

use semantic_vocabulary::{BoundaryMachineId, MachineId, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineDeclaration, ProviderCandidateConformance, StructuralTypeDeclaration,
    TerminalPsiIdentity,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbstractOperationPlan {
    pub psi: TerminalPsiIdentity,
    pub entry: MachineId,
    pub structural_types: StructuralTypeCatalog, // Structural declarations and admitted layout/lifecycle relationships retained for ABI planning.
    pub boundary_machines: Vec<BoundaryMachineDeclaration>, // Exact bodyless boundary declarations available to Unit operations.
    pub provider_candidates: Vec<ProviderCandidateConformance>, // Verifier-approved checked provider catalog.
    pub callables: terminal_psi::TerminalCallableCatalog,
    pub identities: terminal_psi::TerminalIdentityTable, // Sealed identity table every `TerminalIdentityIndex` on this plan resolves against.
    pub functions: Vec<AbstractFunction>,
    pub proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
}

impl AbstractOperationPlan {
    pub fn boundary_machine(&self, id: BoundaryMachineId) -> Option<&BoundaryMachineDeclaration> {
        let index = (id.get() as usize).checked_sub(1);
        if let Some(declaration) = index.and_then(|i| self.boundary_machines.get(i))
            && declaration.id == id
        {
            return Some(declaration);
        }
        self.boundary_machines
            .iter()
            .find(|declaration| declaration.id == id)
    }

    pub fn structural_type(&self, id: StructuralTypeId) -> Option<&StructuralTypeDeclaration> {
        let slice = self.structural_types.as_slice();
        let index = (id.get() as usize).checked_sub(1);
        if let Some(declaration) = index.and_then(|i| slice.get(i))
            && declaration.id == id
        {
            return Some(declaration);
        }
        slice.iter().find(|declaration| declaration.id == id)
    }

    pub fn function(&self, machine: MachineId) -> Option<&AbstractFunction> {
        let index = (machine.get() as usize).checked_sub(1);
        if let Some(function) = index.and_then(|i| self.functions.get(i))
            && function.machine == machine
        {
            return Some(function);
        }
        self.functions
            .iter()
            .find(|function| function.machine == machine)
    }

    pub fn operations(&self) -> impl Iterator<Item = &AbstractOperation> + '_ {
        self.functions.iter().flat_map(AbstractFunction::operations)
    }

    pub fn operation_count(&self) -> u64 {
        self.functions
            .iter()
            .flat_map(|function| &function.blocks)
            .map(|block| block.operations.len() as u64)
            .sum()
    }
}

pub mod ownership;
pub use operation_evidence::fact_transport::{
    self, EntryContractClauseOrigin, EntryContractOrderProvenance, EntryContractRangeProvenance,
    NativeFactTransportBuilder, NativeFactTransportTable, PhysicalCarrier, RetainedProofIdentity,
    SealedSiteFact, SealedSiteOwner,
};
pub use operation_evidence::value_ranges::{
    MachineValueRanges, ProvedValueRanges, SealedIndexOrder, ValueOrder, ValueRange,
};
pub use operation_operands::access_lifecycles::AccessLifecycleOperands;
pub use operation_operands::access_references::{
    AccessReferenceBacking, BorrowedExtentBacking, ResidentReferenceBacking,
};
pub use ownership::CompletionClaimSource;
pub use structural_storage::structural_type_catalog;
pub use structural_storage::structural_type_catalog::StructuralTypeCatalog;
pub mod atomic;
pub use atomic::{
    AbstractAtomicEvent, AbstractAtomicFenceOrdering, AbstractAtomicReadModifyWrite,
    AtomicCoherenceViolation, AtomicResidencyEdge, AtomicResidencySource, PublicationTraceEvent,
    happens_before_atomic_coherence_violation, publication_synchronizes_with,
};
pub mod calls;
pub use calls::{
    AbstractBoundaryResult, AbstractCallSignature, AbstractCallTarget,
    AbstractStructuralCallResult, StructuralCallFormal, StructuralCallResult, call_source,
};
pub mod control_flow;
pub use control_flow::{
    AbstractBlock, AbstractFunction, AbstractStructuralBinding,
    AbstractStructuralCasePayloadBinding, AbstractStructuralCaseSuccessor, AbstractSuccessor,
};
pub mod values;
pub use operation_operands::integer_arithmetic::{
    IntegerArithmetic, IntegerArithmeticOperator, IntegerOverflowPolicy, IntegerShiftDirection,
    IntegerShiftPolicy,
};
pub use values::{
    AbstractFunctionResult, AbstractParameter, AbstractResult, ValueBinding, binding_arguments,
};
pub mod operations;
pub use operation_operands::structural_stores::{
    InstantiatedFieldTypes, StructuralCopyPath, StructuralScalarStoreDestination,
    StructuralWindowRoot,
};
pub use operations::{
    AbstractOperation, ModuleInvocation, OpenedPackageCall, StructuralResultMetadata,
    StructuralResultRole,
};

mod storage_mutations;

pub mod quotients;

mod replay_requirements;
pub use replay_requirements::requires_graph_storage_replay;
