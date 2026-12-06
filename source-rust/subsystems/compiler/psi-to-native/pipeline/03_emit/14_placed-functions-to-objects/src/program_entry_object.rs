//! Object-relative relocation fields for entries already placed within their own function.

use crate::bridge_object::bridge_from_call_field;
use crate::{PlacedForm, RelocationKind, sealed::PlacedFormSealed};
use machine_code::hosted_entry::EntryFixupKind;
use published_object::{HostedProgramObject, PhysicalProgramObject};
use published_object_issuer::OBJECT_PUBLISHER;
use resolved_layout::entries::{ResolvedHostedProgram, ResolvedPhysicalProgram};

impl<Context> PlacedFormSealed for ResolvedHostedProgram<Context> {
    type Published = HostedProgramObject<Context>;

    fn publish_placed(self) -> Self::Published {
        build_hosted_program_object(self)
    }
}
impl<Context> PlacedForm for ResolvedHostedProgram<Context> {}

impl<Context> PlacedFormSealed for ResolvedPhysicalProgram<Context> {
    type Published = PhysicalProgramObject<Context>;

    fn publish_placed(self) -> Self::Published {
        build_physical_program_object(self)
    }
}
impl<Context> PlacedForm for ResolvedPhysicalProgram<Context> {}

fn build_hosted_program_object<Context>(
    placement: ResolvedHostedProgram<Context>,
) -> HostedProgramObject<Context> {
    let (context, entry, imports) = placement.into_parts();
    let relocations = entry
        .fixups
        .iter()
        .map(|field| match field.kind {
            EntryFixupKind::X86Relative32 => RelocationKind::X86_64Relative32,
            EntryFixupKind::Aarch64Branch26 => RelocationKind::Aarch64Branch26,
            EntryFixupKind::Aarch64Page21 => RelocationKind::Aarch64Page21,
            EntryFixupKind::Aarch64PageOffset12 => RelocationKind::Aarch64PageOffset12,
        })
        .collect();
    HostedProgramObject::issue(OBJECT_PUBLISHER, context, entry, imports, relocations)
}

fn build_physical_program_object<Context>(
    placement: ResolvedPhysicalProgram<Context>,
) -> PhysicalProgramObject<Context> {
    let (context, bridge, switch) = placement.into_parts();
    PhysicalProgramObject::issue(
        OBJECT_PUBLISHER,
        context,
        bridge_from_call_field(bridge),
        switch,
    )
}
