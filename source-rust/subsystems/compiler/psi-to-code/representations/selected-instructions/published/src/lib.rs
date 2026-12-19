#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Completed selected-program handoff (`SelectedBody`) from selected optimization into
// register allocation. `SelectedBody::new` requires `SelectedBodyIssuer` and binds
// `Arc<physical_program::NativeBodyFacts>` together with issuer-sealed `SelectedFacts`, so
// downstream stages cannot forge an allocation input from bare `SelectedFactsParts`.
//
// Scope boundary: shared analyses that do not need body-publication metadata consume
// `SelectedFacts` directly from `selected-analysis-facts` rather than depending on this crate.
pub use selected_analysis_facts::issuer;
pub use selected_analysis_facts::{SelectedFacts, SelectedFactsParts};
use std::sync::Arc;

/// Only selected optimization may issue the completed input to allocation.
/// ```compile_fail,E0277
/// fn bypass(parts: selected_body::SelectedFactsParts) -> selected_body::SelectedBody {
///     parts.into()
/// }
/// ```
#[derive(Debug)]
pub struct SelectedBody {
    body: Arc<physical_program::NativeBodyFacts>,
    facts: SelectedFacts,
}
impl SelectedBody {
    pub fn new(
        issuer: selected_analysis_facts::issuer::SelectedBodyIssuer,
        body: Arc<physical_program::NativeBodyFacts>,
        facts: SelectedFactsParts,
    ) -> Self {
        Self {
            body,
            facts: SelectedFacts::new(issuer, facts),
        }
    }
    pub fn instruction_count(&self) -> u64 {
        self.facts.parts().selected.plan.instruction_count()
    }

    pub fn into_parts(self) -> (Arc<physical_program::NativeBodyFacts>, SelectedFacts) {
        (self.body, self.facts)
    }
}
