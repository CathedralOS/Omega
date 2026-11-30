use crate::{
    PhysicalRecipeOrigin as Planner,
    callable_entry::{PlannedCallableEntryTransport, PlannedPrivateEntry},
};
use bound_framed_machine::entries::{self, BoundEntry};
use installation_binding_issuer::BINDER;
use physical_recipes::{
    callable_entry::CallableInstructions, hosted_program::HostedProgram,
    native_foreign_bridge::ForeignAdapterPlan, physical_entry::PhysicalEntryProgram,
};

/// A foreign adapter must carry the frame planner's issuing type.
/// ```compile_fail,E0308
/// fn bind(adapter: physical_recipes::native_foreign_bridge::ForeignAdapterPlan<()>) {
///     let _ = entry_planning::installation_binding::entries::bind_foreign_adapter(adapter);
/// }
/// ```
pub fn bind_foreign_adapter(
    plan: ForeignAdapterPlan<Planner>,
) -> entries::BoundForeignAdapter<Planner> {
    BoundEntry::from_binding(BINDER, plan.into_parts())
}
pub fn bind_hosted_entry<C>(
    plan: HostedProgram<Planner, C>,
) -> entries::BoundHostedEntry<Planner, C> {
    BoundEntry::from_binding(BINDER, plan.into_parts())
}
pub fn bind_physical_entry<C>(
    plan: PhysicalEntryProgram<Planner, C>,
) -> entries::BoundPhysicalEntry<Planner, C> {
    BoundEntry::from_binding(BINDER, plan.into_parts())
}
pub fn bind_callable_entry(
    plan: PlannedCallableEntryTransport,
) -> entries::BoundCallableEntry<Planner> {
    let CallableInstructions {
        context, bridge, ..
    } = plan.into_parts();
    BoundEntry::from_binding(BINDER, (context, bridge))
}
pub fn bind_private_entry(plan: PlannedPrivateEntry) -> entries::BoundPrivateEntry<Planner> {
    let parts = plan.into_parts();
    BoundEntry::from_binding(
        BINDER,
        (parts.identity, bind_callable_entry(parts.transport)),
    )
}
