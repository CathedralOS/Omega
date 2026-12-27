#![deny(clippy::wildcard_enum_match_arm)]
// Stage 04 publication bundle pairing legalized instructions with emission facts and private references.
//
// `NativeBodyPlan` keeps a body's `PreparedInstructionSelection`, its
// `SemanticEmissionFacts`, and the private machine functions it references
// behind private fields so callers cannot mutate or detach them independently.
// Construction is gated on `issuer::LoweringIssuer`, which only target lowering
// can supply; instruction selection consumes the bundle via `into_selection`.

// Scope boundary: this crate only seals and transfers the lowering-to-selection
// handoff. It does not validate instruction legality or perform code emission.
#![forbid(unsafe_code)]

#[path = "../issuer/src/lib.rs"]
pub mod issuer;

use semantic_vocabulary::{MachineDescriptorId, MachineId};
use target_vocabulary::publication::SemanticEmissionFacts;

/// Only target lowering issues the instructions and obligations for a body together.
///
/// ```compile_fail,E0616
/// fn replace_references(plan: &mut native_body_plan::NativeBodyPlan) {
///     plan.private_references.clear();
/// }
/// ```
pub struct NativeBodyPlan {
    descriptors: Vec<(MachineDescriptorId, MachineId)>,
    selection: legalized_operations::PreparedInstructionSelection,
    facts: SemanticEmissionFacts, // Carries the target audit token until `release_audit_token` or `into_selection`.
    private_references: Vec<function_identity::MachineFunctionIdentity>, // Private callees referenced by `selection`; kept private so callers cannot drop them.
}

impl NativeBodyPlan {
    pub fn from_lowering(
        _issuer: crate::issuer::LoweringIssuer,
        selection: legalized_operations::PreparedInstructionSelection,
        facts: SemanticEmissionFacts,
        private_references: Vec<function_identity::MachineFunctionIdentity>,
        descriptors: Vec<(MachineDescriptorId, MachineId)>,
    ) -> Self {
        Self {
            descriptors,
            selection,
            facts,
            private_references,
        }
    }

    /// Machine targets in descriptor ID order for indirect call selection.
    pub fn callable_descriptors(&self) -> &[(MachineDescriptorId, MachineId)] {
        &self.descriptors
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

    /// Scalar ISAs consume graphs in function order and keep descriptor IDs
    /// available until selection of the last indirect call.
    pub fn into_scalar_selection(
        self,
    ) -> (
        legalized_operations::PreparedInstructionSelection,
        Vec<(MachineDescriptorId, MachineId)>,
    ) {
        (self.selection, self.descriptors)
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
