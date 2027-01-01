// Wire codec for direct machine calls (opcode 33) and privileged/unprivileged
// `RegisterAccess` operations (opcode 121), enforcing catalog service-authority
// agreement on both write and read.

use super::super::super::CodecError;
use super::super::super::wire::{Reader, Writer};
use super::super::super::wire_fields::{
    ClaimTransfers, CrashRoutes, Field, Id, Ids, OptionalId, ScalarTerms, SelectedEvidence,
};
use semantic_vocabulary::{MachineId, ObligationId, ProofTerm, ScalarTerm, ServiceId, ValueId};
use terminal_psi::{
    ClaimTransfer, CrashRouteBucket, OperationKind, OutcomeSpecificCallEvidence,
    RegisterAccessEvent, RegisterOperation, StructuralArgument, ThinList,
};

pub(crate) enum DirectCall<'a> {
    Scalar {
        callee: MachineId,
        arguments: &'a ThinList<ValueId>,
        erased_arguments: &'a ThinList<ScalarTerm>,
        erased_proof_arguments: &'a ThinList<ProofTerm>,
        requirement_obligations: &'a ThinList<ObligationId>,
        crash_continuations: &'a ThinList<CrashRouteBucket>,
    },
    Unit {
        callee: MachineId,
        arguments: &'a ThinList<ValueId>,
        erased_arguments: &'a ThinList<ScalarTerm>,
        erased_proof_arguments: &'a ThinList<ProofTerm>,
        structural_arguments: &'a ThinList<StructuralArgument>,
        claim_transfers: &'a ThinList<ClaimTransfer>,
        requirement_obligations: &'a ThinList<ObligationId>,
        crash_continuations: &'a ThinList<CrashRouteBucket>,
    },
    StructuralScalar {
        callee: MachineId,
        arguments: &'a ThinList<ValueId>,
        erased_arguments: &'a ThinList<ScalarTerm>,
        erased_proof_arguments: &'a ThinList<ProofTerm>,
        structural_arguments: &'a ThinList<StructuralArgument>,
        claim_transfers: &'a ThinList<ClaimTransfer>,
        requirement_obligations: &'a ThinList<ObligationId>,
        crash_continuations: &'a ThinList<CrashRouteBucket>,
    },
    Structural {
        callee: MachineId,
        structural_arguments: &'a ThinList<StructuralArgument>,
        claim_transfers: &'a ThinList<ClaimTransfer>,
        requirement_obligations: &'a ThinList<ObligationId>,
        crash_continuations: &'a ThinList<CrashRouteBucket>,
        selected_evidence: &'a ThinList<OutcomeSpecificCallEvidence>,
    },
    StructuralWithScalarArguments {
        callee: MachineId,
        arguments: &'a ThinList<ValueId>,
        erased_arguments: &'a ThinList<ScalarTerm>,
        erased_proof_arguments: &'a ThinList<ProofTerm>,
        structural_arguments: &'a ThinList<StructuralArgument>,
        claim_transfers: &'a ThinList<ClaimTransfer>,
        requirement_obligations: &'a ThinList<ObligationId>,
        crash_continuations: &'a ThinList<CrashRouteBucket>,
        selected_evidence: &'a ThinList<OutcomeSpecificCallEvidence>,
    },
}

// @Volatile: opcode 33 carries a `DirectCallKind` sub-tag (1..=5); retired direct-call opcodes
// 34, 39, 41, and 50 fail closed.
use super::id_widths::{BodyColumns, Inputs, Places, Widths};
pub(super) fn encode_direct_call(
    widths: Option<Widths>,
    writer: &mut Writer,
    call: DirectCall<'_>,
) -> Result<(), CodecError> {
    writer.u8(33);
    match call {
        DirectCall::Scalar {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            requirement_obligations,
            crash_continuations,
        } => {
            writer.u8(1);
            Id::write(writer, &callee)?;
            Inputs::write(writer, arguments, widths)?;
            ScalarTerms::write(writer, erased_arguments)?;
            super::id_widths::ProofInputs::write(writer, erased_proof_arguments, widths)?;
            Ids::write(writer, requirement_obligations)?;
            CrashRoutes::write(writer, crash_continuations)
        }
        DirectCall::Unit {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } => {
            writer.u8(2);
            Id::write(writer, &callee)?;
            Inputs::write(writer, arguments, widths)?;
            ScalarTerms::write(writer, erased_arguments)?;
            super::id_widths::ProofInputs::write(writer, erased_proof_arguments, widths)?;
            Places::write(writer, structural_arguments, widths)?;
            ClaimTransfers::write(writer, claim_transfers)?;
            Ids::write(writer, requirement_obligations)?;
            CrashRoutes::write(writer, crash_continuations)
        }
        DirectCall::StructuralScalar {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } => {
            writer.u8(3);
            Id::write(writer, &callee)?;
            Inputs::write(writer, arguments, widths)?;
            ScalarTerms::write(writer, erased_arguments)?;
            super::id_widths::ProofInputs::write(writer, erased_proof_arguments, widths)?;
            Places::write(writer, structural_arguments, widths)?;
            ClaimTransfers::write(writer, claim_transfers)?;
            Ids::write(writer, requirement_obligations)?;
            CrashRoutes::write(writer, crash_continuations)
        }
        DirectCall::Structural {
            callee,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
        } => {
            writer.u8(4);
            Id::write(writer, &callee)?;
            Places::write(writer, structural_arguments, widths)?;
            ClaimTransfers::write(writer, claim_transfers)?;
            Ids::write(writer, requirement_obligations)?;
            CrashRoutes::write(writer, crash_continuations)?;
            SelectedEvidence::write(writer, selected_evidence)
        }
        DirectCall::StructuralWithScalarArguments {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
        } => {
            writer.u8(5);
            Id::write(writer, &callee)?;
            Inputs::write(writer, arguments, widths)?;
            ScalarTerms::write(writer, erased_arguments)?;
            super::id_widths::ProofInputs::write(writer, erased_proof_arguments, widths)?;
            Places::write(writer, structural_arguments, widths)?;
            ClaimTransfers::write(writer, claim_transfers)?;
            Ids::write(writer, requirement_obligations)?;
            CrashRoutes::write(writer, crash_continuations)?;
            SelectedEvidence::write(writer, selected_evidence)
        }
    }
}

pub(super) fn decode_direct_call(
    mut columns: Option<&mut BodyColumns>,
    reader: &mut Reader<'_>,
) -> Result<OperationKind, CodecError> {
    Ok(match reader.u8()? {
        1 => OperationKind::Call {
            callee: Id::read(reader)?,
            arguments: Inputs::read(reader, columns.as_deref_mut())?,
            erased_arguments: ScalarTerms::read(reader)?,
            erased_proof_arguments: super::id_widths::ProofInputs::read(
                reader,
                columns.as_deref_mut(),
            )?,
            requirement_obligations: Ids::read(reader)?,
            crash_continuations: CrashRoutes::read(reader)?,
        },
        2 => OperationKind::CallUnit {
            callee: Id::read(reader)?,
            arguments: Inputs::read(reader, columns.as_deref_mut())?,
            erased_arguments: ScalarTerms::read(reader)?,
            erased_proof_arguments: super::id_widths::ProofInputs::read(
                reader,
                columns.as_deref_mut(),
            )?,
            structural_arguments: Places::read(reader, columns)?,
            claim_transfers: ClaimTransfers::read(reader)?,
            requirement_obligations: Ids::read(reader)?,
            crash_continuations: CrashRoutes::read(reader)?,
        },
        3 => OperationKind::CallStructuralScalar {
            callee: Id::read(reader)?,
            arguments: Inputs::read(reader, columns.as_deref_mut())?,
            erased_arguments: ScalarTerms::read(reader)?,
            erased_proof_arguments: super::id_widths::ProofInputs::read(
                reader,
                columns.as_deref_mut(),
            )?,
            structural_arguments: Places::read(reader, columns)?,
            claim_transfers: ClaimTransfers::read(reader)?,
            requirement_obligations: Ids::read(reader)?,
            crash_continuations: CrashRoutes::read(reader)?,
        },
        4 => OperationKind::CallStructural {
            callee: Id::read(reader)?,
            structural_arguments: Places::read(reader, columns)?,
            claim_transfers: ClaimTransfers::read(reader)?,
            requirement_obligations: Ids::read(reader)?,
            crash_continuations: CrashRoutes::read(reader)?,
            selected_evidence: SelectedEvidence::read(reader)?,
        },
        5 => OperationKind::CallStructuralWithScalarArguments {
            callee: Id::read(reader)?,
            arguments: Inputs::read(reader, columns.as_deref_mut())?,
            erased_arguments: ScalarTerms::read(reader)?,
            erased_proof_arguments: super::id_widths::ProofInputs::read(
                reader,
                columns.as_deref_mut(),
            )?,
            structural_arguments: Places::read(reader, columns)?,
            claim_transfers: ClaimTransfers::read(reader)?,
            requirement_obligations: Ids::read(reader)?,
            crash_continuations: CrashRoutes::read(reader)?,
            selected_evidence: SelectedEvidence::read(reader)?,
        },
        tag => return Err(CodecError::InvalidTag("DirectCallKind", tag)),
    })
}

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
    // Tag 121 is the single canonical RegisterAccess opcode (retired tag 126
    // fails closed); `OptionalId` carries the service handle when required.
    writer.u8(121);
    OptionalId::write(writer, &service)?;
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

pub(crate) fn decode_register_access(reader: &mut Reader<'_>) -> Result<OperationKind, CodecError> {
    let service = OptionalId::read(reader)?;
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
