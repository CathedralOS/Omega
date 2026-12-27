//! Checked operand and completion facts, indexed by the original invocation site.
use semantic_vocabulary::{
    BoundaryCompletion, BoundaryMachineId, InvocationSite, MachineId, ValueId,
};
use terminal_psi::{OperationResult, StructuralArgument};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryCall {
    pub machine: MachineId,
    pub site: InvocationSite,
    pub boundary: BoundaryMachineId,
    pub completion: BoundaryCompletion,
    pub arguments: std::sync::Arc<[ValueId]>,
    pub structural_arguments: std::sync::Arc<[StructuralArgument]>,
    pub result: Option<OperationResult>,
    pub receipts: std::sync::Arc<[terminal_psi::CompletionReceipt]>,
    pub ordinal: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundarySupply {
    pub boundary: BoundaryMachineId,
    pub declaration: std::sync::Arc<terminal_psi::BoundaryMachineDeclaration>,
    pub requirement: std::sync::Arc<str>,
    pub completion: BoundaryCompletion,
    pub foreign: Option<std::sync::Arc<crate::NormalizedForeignCallBinding>>,
    pub native: Option<crate::NativeBindingExecution>,
    pub inline_run: bool,
    pub plan: Option<(usize, [u8; 32])>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperatorFact {
    Direct(MachineId),
    FloatComparison,
    IntegerComparison,
    Unsupported,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PhysicalOperations {
    pub operators: std::sync::Arc<
        [(
            MachineId,
            semantic_vocabulary::OperationId,
            usize,
            OperatorFact,
        )],
    >,
    pub writes: std::sync::Arc<
        [(
            MachineId,
            semantic_vocabulary::OperationId,
            semantic_vocabulary::ServiceId,
            u16,
            u8,
        )],
    >,
    pub candidates: std::sync::Arc<[terminal_psi::ProviderCandidateConformance]>,
    pub coverage: Option<boundary_applications::TerminalBoundaryApplicationCoverage>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BoundaryCalls {
    pub operations: PhysicalOperations,
    pub plans: std::sync::Arc<[crate::provider_plans::NativeSelectedProviderPlan]>,
    pub layouts: structural_storage::structural_type_catalog::StructuralTypeCatalog,
    pub native_digest: [u8; 32],
    pub calling: std::sync::Arc<[calling_conventions::BoundaryCallingApplication]>,
    sites: std::sync::Arc<[BoundaryCall]>,
    supplies: std::sync::Arc<[BoundarySupply]>,
}

impl BoundaryCalls {
    pub fn new(
        layouts: structural_storage::structural_type_catalog::StructuralTypeCatalog,
        native_digest: [u8; 32],
        calling: impl Into<std::sync::Arc<[calling_conventions::BoundaryCallingApplication]>>,
        operations: PhysicalOperations,
        plans: impl Into<std::sync::Arc<[crate::provider_plans::NativeSelectedProviderPlan]>>,
        mut sites: Vec<BoundaryCall>,
        mut supplies: Vec<BoundarySupply>,
    ) -> Result<Self, &'static str> {
        sites.sort_unstable_by_key(|row| (row.machine, row.site));
        supplies.sort_unstable_by_key(|row| row.boundary);
        if sites
            .windows(2)
            .any(|pair| (pair[0].machine, pair[0].site) == (pair[1].machine, pair[1].site))
            || supplies
                .windows(2)
                .any(|pair| pair[0].boundary == pair[1].boundary)
        {
            return Err("duplicate boundary or invocation site in admitted call facts");
        }
        Ok(Self {
            plans: plans.into(),
            operations,
            layouts,
            native_digest,
            calling: calling.into(),
            sites: sites.into(),
            supplies: supplies.into(),
        })
    }

    pub fn original_sites(&self) -> impl Iterator<Item = &BoundaryCall> {
        self.sites.iter()
    }

    pub fn site(&self, machine: MachineId, site: InvocationSite) -> Option<&BoundaryCall> {
        let index = self
            .sites
            .binary_search_by_key(&(machine, site), |row| (row.machine, row.site))
            .ok()?;
        self.sites.get(index)
    }

    pub fn supply(&self, boundary: BoundaryMachineId) -> Option<&BoundarySupply> {
        let index = self
            .supplies
            .binary_search_by_key(&boundary, |row| row.boundary)
            .ok()?;
        self.supplies.get(index)
    }
}
