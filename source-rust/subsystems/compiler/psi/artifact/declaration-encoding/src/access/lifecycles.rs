// Encodes and decodes `TerminalAccessLifecyclePlan` catalogs, sharing
// validated field-placement encoding with `access::views`.
use crate::CodecError;
use crate::fields::{Field, Flag, Id, Ids, Index, List, Nominal, Optional, OptionalId, Text, U64};
use crate::wire::{Reader, Writer, decode_canonical, decode_counted};
use crate::{wire_enum, wire_record};
use terminal_psi::{
    TargetLayoutInput, TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
    TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessProfileRequirement,
    TerminalAccessStorage,
};

/// Writes each lifecycle with the placement and storage its operations use.
pub fn encode_access_lifecycle_catalog(
    plans: &[TerminalAccessLifecyclePlan],
) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    writer.counted("access lifecycle plans", plans, encode)?;
    Ok(writer.finish())
}

// Decodes through `decode_canonical` so any byte stream whose re-encoding
// differs from the input is rejected at ingress.
pub fn decode_access_lifecycle_catalog(
    bytes: &[u8],
) -> Result<Vec<TerminalAccessLifecyclePlan>, CodecError> {
    decode_canonical(
        bytes,
        |reader| decode_counted(reader, decode),
        |plans| encode_access_lifecycle_catalog(plans),
    )
}

wire_record! {
    Target: TargetLayoutInput {
        target: Text,
        pointer_size: U64,
        pointer_alignment: U64,
        case_tag_size: U64,
        case_tag_alignment: U64,
        little_endian: Flag,
    }
    ProfileRequirement: TerminalAccessProfileRequirement {
        boundary: Id,
        owner: Nominal,
        callable: Index,
    }
}

wire_enum! {
    Execution: TerminalAccessLifecycleExecution, "access lifecycle execution" {
        0 => SelectedProvider,
        1 => CompilerPrimitive {
            profile_type: OptionalId,
            profile_requirements: List<ProfileRequirement>,
        },
    }
}

pub fn encode(writer: &mut Writer, plan: &TerminalAccessLifecyclePlan) -> Result<(), CodecError> {
    writer.id(plan.boundary);
    Optional::<Target>::write(writer, &plan.target)?;
    match plan.operation {
        TerminalAccessLifecycleOperation::View => {}
    }
    Execution::write(writer, &plan.execution)?;
    writer.id(plan.schema);
    Ids::write(writer, &plan.image_fields)?;
    let storage = &plan.storage;
    writer.id(storage.carrier);
    match storage.owner {
        TerminalAccessOwner::Extent => {}
    }
    writer.id(storage.base);
    writer.id(storage.length);
    writer.id(storage.granted);
    for identity in [
        plan.policy_identity,
        plan.policy_plan_machine_identity,
        plan.schema_identity,
    ] {
        Index::write(writer, &identity)?;
    }
    crate::access::views::encode_placement(writer, &plan.placement)
}

pub fn decode(reader: &mut Reader<'_>) -> Result<TerminalAccessLifecyclePlan, CodecError> {
    let boundary = Id::read(reader)?;
    let target = Optional::<Target>::read(reader)?;
    let execution = Execution::read(reader)?;
    let schema = Id::read(reader)?;
    let image_fields = Ids::read(reader)?;
    let carrier = Id::read(reader)?;
    let base = Id::read(reader)?;
    let length = Id::read(reader)?;
    let granted = Id::read(reader)?;
    Ok(TerminalAccessLifecyclePlan {
        boundary,
        target,
        operation: TerminalAccessLifecycleOperation::View,
        execution,
        schema,
        image_fields,
        storage: TerminalAccessStorage {
            carrier,
            owner: TerminalAccessOwner::Extent,
            base,
            length,
            granted,
        },
        policy_identity: Index::read(reader)?,
        policy_plan_machine_identity: Index::read(reader)?,
        schema_identity: Index::read(reader)?,
        placement: crate::access::views::decode_placement(reader)?,
    })
}
