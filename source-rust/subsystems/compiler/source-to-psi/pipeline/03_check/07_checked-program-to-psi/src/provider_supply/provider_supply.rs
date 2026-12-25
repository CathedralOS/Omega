// Stage 07 classifies boundaries while accepting the module. The product
// driver closes provider demand against that module's logical reach. Only
// the accepted summary can seal the result to the published artifact.
mod demand;

pub use source_provider_publication::{PublishedTargetProviders, SourceProviderDemand};
use terminal_psi::TerminalModule;

/// This classification consumes an already checked declaration; it grants no
/// native execution. Target realization independently rejoins its core link.
pub(crate) fn is_direct_compiler_primitive(
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    boundary.declaration.as_ref().is_some_and(|declaration| {
        matches!(
            declaration.execution,
            terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
                | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
                | terminal_psi::CheckedBoundaryExecution::AccessView
                | terminal_psi::CheckedBoundaryExecution::CoreResident(_)
                | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreEach(_)
                | terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptFinishCompletion
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
                | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
                | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte
                | terminal_psi::CheckedBoundaryExecution::AlphaHeapAllocate
        )
    })
}

/// Collect all compiler-generated accessor boundaries from `access_view_plans`
/// once into a dense bitset so loops over boundary declarations check membership
/// in O(1) instead of rescanning every plan, field, and operation.
pub(crate) fn generated_accessor_boundaries(
    module: &TerminalModule,
) -> arena::IdSet<semantic_vocabulary::BoundaryMachineId> {
    let mut accessor_boundaries = arena::IdSet::new();
    for plan in &module.access.access_view_plans {
        for field in &plan.fields {
            for operation in &field.operations {
                accessor_boundaries.insert(operation.boundary);
            }
        }
    }
    accessor_boundaries
}
