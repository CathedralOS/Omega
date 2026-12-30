// Lazy leaf-by-leaf borrow-region query trait (`ReferenceResultShape`).

use crate::{BoundaryMachineResult, StructuralAccess, TerminalDynamicReferenceRegion};
use semantic_vocabulary::StructuralTypeId;

/// Borrow result regions one leaf at a time. A selected declaration can
/// share one input union across many result leaves without first copying
/// that union into a result-by-input table.
pub trait ReferenceResultShape {
    fn result(&self) -> std::borrow::Cow<'_, BoundaryMachineResult>;
    fn maximum_reference_leaves(&self) -> usize;
    fn reference_regions<'a>(
        &'a self,
        path: &'a [crate::StructuralPathSegment],
    ) -> impl Iterator<
        Item = Result<std::borrow::Cow<'a, TerminalDynamicReferenceRegion>, &'static str>,
    > + 'a;
    fn structural_parameter_count(&self) -> usize;
    fn structural_parameter(&self, index: usize) -> Option<(StructuralTypeId, StructuralAccess)>;
}
