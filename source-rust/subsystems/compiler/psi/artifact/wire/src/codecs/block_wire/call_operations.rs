// Wire codec for privileged and unprivileged `RegisterAccess` operations,
// enforcing catalog service-authority agreement on both write and read.

use super::super::super::CodecError;
use super::super::super::wire::{Reader, Writer};
use semantic_vocabulary::ServiceId;
use terminal_psi::{OperationKind, RegisterAccessEvent, RegisterOperation};

pub(crate) fn encode_register_access(
    writer: &mut Writer,
    service: Option<ServiceId>,
    event: RegisterAccessEvent,
) -> Result<(), CodecError> {
    if !event.operation().is_admitted()
        || service.is_some() != event.operation().requires_service_authority()
    {
        return crate::codec_error::malformed(
            "register access disagrees with its catalog service authority",
        );
    }
    // Tag 121 requires a leading `ServiceId` for privileged operations; tag 126
    // encodes unprivileged catalog operations without a service handle.
    if let Some(service) = service {
        writer.u8(121);
        writer.id(service);
    } else {
        writer.u8(126);
    }
    writer.u16(event.operation().catalog_tag());
    for value in event.inputs() {
        writer.id(*value);
    }
    if let RegisterAccessEvent::PrefetchRead { source, .. } = event {
        writer.id(source);
    }
    if let RegisterAccessEvent::ModelSpecificEntryWrite { target, .. } = event {
        writer.id(target);
    }
    Ok(())
}

pub(crate) fn decode_register_access(
    reader: &mut Reader<'_>,
    requires_service: bool,
) -> Result<OperationKind, CodecError> {
    let service = requires_service
        .then(|| reader.id("ServiceId"))
        .transpose()?;
    let operation = RegisterOperation::from_catalog_tag(reader.u16()?).ok_or(
        CodecError::MalformedStructuralFoundation("unknown register access catalog identity"),
    )?;
    if service.is_some() != operation.requires_service_authority() {
        return crate::codec_error::malformed(
            "register access wire tag disagrees with catalog service authority",
        );
    }
    let event = match operation {
        RegisterOperation::GlobalDescriptorTable(_)
        | RegisterOperation::FxState(_)
        | RegisterOperation::PrivilegeExit(_)
        | RegisterOperation::TaskRegisterActivate
        | RegisterOperation::TaskRegisterRead
        | RegisterOperation::SegmentReload(_)
        | RegisterOperation::SegmentRead(_) => {
            return crate::codec_error::malformed(
                "descriptor-table operations require a checked structural operand",
            );
        }
        RegisterOperation::MemoryFence(kind) => RegisterAccessEvent::MemoryFence { kind },
        RegisterOperation::CpuPause => RegisterAccessEvent::CpuPause,
        RegisterOperation::CpuNop => RegisterAccessEvent::CpuNop,
        RegisterOperation::PrefetchRead { streaming } => RegisterAccessEvent::PrefetchRead {
            source: reader.id("PlaceId")?,
            streaming,
        },
        RegisterOperation::ProcessorHalt => RegisterAccessEvent::ProcessorHalt,
        RegisterOperation::SwapGsBase => RegisterAccessEvent::SwapGsBase,
        RegisterOperation::SoftwareInterrupt(vector) => {
            RegisterAccessEvent::SoftwareInterrupt { vector }
        }
        RegisterOperation::InterruptControl(kind) => RegisterAccessEvent::InterruptControl { kind },
        RegisterOperation::SystemRead(register) => RegisterAccessEvent::Read { register },
        RegisterOperation::SystemWrite(register) => RegisterAccessEvent::Write {
            register,
            value: reader.id("ValueId")?,
        },
        RegisterOperation::PortRead => RegisterAccessEvent::PortRead {
            port: reader.id("ValueId")?,
        },
        RegisterOperation::PortWrite => RegisterAccessEvent::PortWrite {
            port: reader.id("ValueId")?,
            value: reader.id("ValueId")?,
        },
        RegisterOperation::PortRead16 => RegisterAccessEvent::PortRead16 {
            port: reader.id("ValueId")?,
        },
        RegisterOperation::PortWrite16 => RegisterAccessEvent::PortWrite16 {
            port: reader.id("ValueId")?,
            value: reader.id("ValueId")?,
        },
        RegisterOperation::PortRead32 => RegisterAccessEvent::PortRead32 {
            port: reader.id("ValueId")?,
        },
        RegisterOperation::PortWrite32 => RegisterAccessEvent::PortWrite32 {
            port: reader.id("ValueId")?,
            value: reader.id("ValueId")?,
        },
        RegisterOperation::ModelSpecificRead => RegisterAccessEvent::ModelSpecificRead {
            index: reader.id("ValueId")?,
        },
        RegisterOperation::ModelSpecificWrite => RegisterAccessEvent::ModelSpecificWrite {
            index: reader.id("ValueId")?,
            value: reader.id("ValueId")?,
        },
        RegisterOperation::ModelSpecificEntryWrite => {
            RegisterAccessEvent::ModelSpecificEntryWrite {
                index: reader.id("ValueId")?,
                target: reader.id("MachineId")?,
            }
        }
        RegisterOperation::CpuFeatureProbe(_) => {
            return crate::codec_error::malformed("native probe in portable register access");
        }
        RegisterOperation::TimeStampCounterRead => RegisterAccessEvent::TimeStampCounterRead,
    };
    Ok(OperationKind::RegisterAccess { service, event })
}
