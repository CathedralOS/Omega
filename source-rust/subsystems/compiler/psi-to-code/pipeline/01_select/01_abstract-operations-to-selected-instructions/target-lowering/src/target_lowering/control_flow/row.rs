// Bundles the per-block lowering context passed into each operation lowerer so
// handlers can split borrows between read-only metadata and mutable outputs.

use super::LiveDefinitions;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use semantic_vocabulary::{EdgeId, OperationId};
use target_operations::TargetUnitOperation;

#[derive(Debug, Clone, Default)]
pub(crate) struct ProvenanceBuilder {
    pub(crate) operations: Vec<OperationId>,
    pub(crate) edges: Vec<EdgeId>,
}

pub(crate) type RowParts<'s, 'a> = (
    &'a optimization_unit::PsiOptimizationFunction,
    &'a StructuralTypeLookup<'a>,
    &'s mut LiveDefinitions<'a>,
    &'s mut Vec<TargetUnitOperation>,
    &'s mut ProvenanceBuilder,
);

pub(crate) type RowView<'s, 'a> = (
    &'a optimization_unit::PsiOptimizationFunction,
    &'a StructuralTypeLookup<'a>,
    &'s LiveDefinitions<'a>,
    &'s mut Vec<TargetUnitOperation>,
    &'s mut ProvenanceBuilder,
);

pub(crate) struct RowSite<'s, 'a> {
    pub(crate) function: &'a optimization_unit::PsiOptimizationFunction, // Enclosing function being lowered.
    pub(crate) inlined_origins: &'a abstract_operations::InlinedProvenanceOrigins, // Caller inlined provenance origins.
    pub(crate) types: &'a StructuralTypeLookup<'a>, // Unit structural type and layout catalog.
    pub(crate) live: &'s mut LiveDefinitions<'a>, // Dominator-scoped and flow-sensitive live state.
    pub(crate) operations: &'s mut Vec<TargetUnitOperation>, // Output buffer for the current basic block.
    pub(crate) provenance: &'s mut ProvenanceBuilder, // Psi operation/edge provenance recorded for this block.
}

impl<'s, 'a> RowSite<'s, 'a> {
    pub(crate) fn new(
        function: &'a optimization_unit::PsiOptimizationFunction,
        inlined_origins: &'a abstract_operations::InlinedProvenanceOrigins,
        types: &'a StructuralTypeLookup<'a>,
        live: &'s mut LiveDefinitions<'a>,
        operations: &'s mut Vec<TargetUnitOperation>,
        provenance: &'s mut ProvenanceBuilder,
    ) -> Self {
        Self {
            function,
            inlined_origins,
            types,
            live,
            operations,
            provenance,
        }
    }

    pub(crate) fn parts(&mut self) -> RowParts<'_, 'a> {
        (
            self.function,
            self.types,
            self.live,
            self.operations,
            self.provenance,
        )
    }

    pub(crate) fn view(&mut self) -> RowView<'_, 'a> {
        (
            self.function,
            self.types,
            self.live,
            self.operations,
            self.provenance,
        )
    }

    pub(crate) fn establish_home(
        &mut self,
        psi_operation: semantic_vocabulary::OperationId,
        result: &'a terminal_psi::StructuralOperationResult,
    ) -> Result<
        target_operations::TargetStructuralHomeRequirement,
        crate::target_lowering::LoweringError,
    > {
        super::aggregate_results::established_home(
            self.live,
            psi_operation,
            result,
            self.types,
            self.function.machine,
        )
    }
}
