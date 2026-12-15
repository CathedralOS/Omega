//! Stage 04 publishes the prepared instructions, their emission facts and the
//! private functions they reference together for instruction selection.
#![forbid(unsafe_code)]

#[path = "../issuer/src/lib.rs"]
pub mod issuer;

use target_vocabulary::publication::SemanticEmissionFacts;

/// Only target lowering issues the instructions and obligations for a body together.
///
/// ```compile_fail,E0616
/// fn replace_references(plan: &mut native_body_plan::NativeBodyPlan) {
///     plan.private_references.clear();
/// }
/// ```
pub struct NativeBodyPlan {
    selection: legalized_operations::PreparedInstructionSelection,
    facts: SemanticEmissionFacts,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
}

impl NativeBodyPlan {
    pub fn from_lowering(
        _issuer: crate::issuer::LoweringIssuer,
        selection: legalized_operations::PreparedInstructionSelection,
        facts: SemanticEmissionFacts,
        private_references: Vec<function_identity::MachineFunctionIdentity>,
    ) -> Self {
        Self {
            selection,
            facts,
            private_references,
        }
    }

    pub const fn semantic_facts(&self) -> &SemanticEmissionFacts {
        &self.facts
    }

    pub fn release_audit_token(&mut self) {
        self.facts.release_target_audit();
    }

    pub fn private_references(&self) -> &[function_identity::MachineFunctionIdentity] {
        &self.private_references
    }

    pub const fn selections(&self) -> &optimization_core::OptimizationSelections {
        &self.selection.selections
    }

    pub fn into_selection(
        self,
    ) -> (
        legalized_operations::PreparedInstructionSelection,
        SemanticEmissionFacts,
        Vec<function_identity::MachineFunctionIdentity>,
    ) {
        (self.selection, self.facts, self.private_references)
    }

    pub fn execution_plan(&self) -> &legalized_operations::PreparedExecutionPlan {
        &self.selection.plan
    }
}
