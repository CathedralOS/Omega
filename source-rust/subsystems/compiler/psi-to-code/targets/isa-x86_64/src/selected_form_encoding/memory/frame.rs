// Encodes and validates stack-frame address, scalar, float64, and
// packed loads and stores, handling both direct RSP-relative displacements and
// over-aligned frame slots.

use super::*;
use register_model::RegisterConstraintKey;

#[derive(Clone, Copy)]
enum FrameAccess {
    Address,
    Load { width: u8 },
    Store { width: u8 },
    FloatLoad64,
    FloatStore64,
    PackedLoad128,
    PackedStore128,
    Wide { width: u8, load: bool },
}

struct FrameRequest {
    access: FrameAccess,
    constraint_key: RegisterConstraintKey, // Lookup key into the canonical register constraint catalog.
    data_or_addr: RegisterViewId, // Destination register (address/load) or value register (store).
    scratch: Option<RegisterViewId>, // Distinct GPR64 scratch required for over-aligned stores and XMM accesses.
    member_offset: u32, // Byte offset within an aligned frame slot added after alignment masking.
}

fn canonical_rsp_view_id(
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<RegisterViewId, Error> {
    if physical.identity() == crate::canonical_x86_64_physical_register_model_identity() {
        static CANONICAL_RSP_VIEW_ID: std::sync::OnceLock<RegisterViewId> =
            std::sync::OnceLock::new();
        return Ok(*CANONICAL_RSP_VIEW_ID.get_or_init(|| {
            physical
                .model()
                .view_named("rsp")
                .expect("canonical x86-64 rsp view")
                .id
        }));
    }
    physical
        .model()
        .view_named("rsp")
        .map(|view| view.id)
        .ok_or(Error::EncodedFormMismatch)
}

fn validate_gpr64_operands(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<(), Error> {
    for &operand_id in operands {
        resolve_gpr64_code(physical, operand_id)?;
    }
    Ok(())
}

fn resolve_xmm_128(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<(), Error> {
    target_x86_64::X86VectorBank::Xmm
        .encoding(physical, view_id)
        .map(|_| ())
        .ok_or(Error::EncodedFormMismatch)
}

fn parse_request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<FrameRequest, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (family, access, constraint_key, slot, member_offset) = match kind {
        Kind::FrameAddress { slot, byte_offset } => (
            Family::FrameAddress,
            FrameAccess::Address,
            crate::X86_64_FRAME_ADDRESS,
            slot,
            byte_offset,
        ),
        Kind::Load8Frame { slot, byte_offset } => (
            Family::Load8Frame,
            FrameAccess::Load { width: 1 },
            crate::X86_64_LOAD8_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Load16Frame { slot, byte_offset } => (
            Family::Load16Frame,
            FrameAccess::Load { width: 2 },
            crate::X86_64_LOAD16_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Load32Frame { slot, byte_offset } => (
            Family::Load32Frame,
            FrameAccess::Load { width: 4 },
            crate::X86_64_LOAD32_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Load64Frame { slot, byte_offset } => (
            Family::Load64Frame,
            FrameAccess::Load { width: 8 },
            crate::X86_64_LOAD64_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Store8Frame { slot, byte_offset } => (
            Family::Store8Frame,
            FrameAccess::Store { width: 1 },
            crate::X86_64_STORE8_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Store16Frame { slot, byte_offset } => (
            Family::Store16Frame,
            FrameAccess::Store { width: 2 },
            crate::X86_64_STORE16_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Store32Frame { slot, byte_offset } => (
            Family::Store32Frame,
            FrameAccess::Store { width: 4 },
            crate::X86_64_STORE32_FRAME,
            slot,
            byte_offset,
        ),
        Kind::Store64 { slot, byte_offset } => (
            Family::Store64,
            FrameAccess::Store { width: 8 },
            crate::X86_64_STORE64,
            slot,
            byte_offset,
        ),
        Kind::LoadFloat64Frame { slot, byte_offset } => (
            Family::LoadFloat64Frame,
            FrameAccess::FloatLoad64,
            crate::X86_64_LOAD_FLOAT64_FRAME,
            slot,
            byte_offset,
        ),
        Kind::StoreFloat64Frame { slot, byte_offset } => (
            Family::StoreFloat64Frame,
            FrameAccess::FloatStore64,
            crate::X86_64_STORE_FLOAT64_FRAME,
            slot,
            byte_offset,
        ),
        Kind::PackedLoad128Frame { slot, byte_offset } => (
            Family::PackedLoad128Frame,
            FrameAccess::PackedLoad128,
            crate::X86_64_PACKED_LOAD_128_FRAME,
            slot,
            byte_offset,
        ),
        Kind::PackedStore128Frame { slot, byte_offset } => (
            Family::PackedStore128Frame,
            FrameAccess::PackedStore128,
            crate::X86_64_PACKED_STORE_128_FRAME,
            slot,
            byte_offset,
        ),
        Kind::PackedLoad256Frame { slot, byte_offset } => (
            Family::PackedLoad256Frame,
            FrameAccess::Wide {
                width: 32,
                load: true,
            },
            crate::X86_64_PACKED_LOAD_256_FRAME,
            slot,
            byte_offset,
        ),
        Kind::PackedStore256Frame { slot, byte_offset } => (
            Family::PackedStore256Frame,
            FrameAccess::Wide {
                width: 32,
                load: false,
            },
            crate::X86_64_PACKED_STORE_256_FRAME,
            slot,
            byte_offset,
        ),
        Kind::PackedLoad512Frame { slot, byte_offset } => (
            Family::PackedLoad512Frame,
            FrameAccess::Wide {
                width: 64,
                load: true,
            },
            crate::X86_64_PACKED_LOAD_512_FRAME,
            slot,
            byte_offset,
        ),
        Kind::PackedStore512Frame { slot, byte_offset } => (
            Family::PackedStore512Frame,
            FrameAccess::Wide {
                width: 64,
                load: false,
            },
            crate::X86_64_PACKED_STORE_512_FRAME,
            slot,
            byte_offset,
        ),
        _ => return Err(Error::AlternativeMismatch),
    };
    let is_store = matches!(
        access,
        FrameAccess::Store { .. }
            | FrameAccess::FloatStore64
            | FrameAccess::PackedStore128
            | FrameAccess::Wide { load: false, .. }
    );
    // `ActivationBase` only allows zero-offset address materialization; stores
    // may never target `ActivationBase` or caller-owned `Incoming` argument slots.
    match access {
        FrameAccess::Address => {
            if matches!(slot.expand(), FrameStorageSlotId::ActivationBase) && member_offset != 0 {
                return Err(Error::EncodedFormMismatch);
            }
        }
        _ if is_store => {
            if matches!(
                slot.expand(),
                FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Incoming { .. }
            ) {
                return Err(Error::EncodedFormMismatch);
            }
        }
        FrameAccess::Wide { .. }
        | FrameAccess::Load { .. }
        | FrameAccess::Store { .. }
        | FrameAccess::FloatLoad64
        | FrameAccess::FloatStore64
        | FrameAccess::PackedLoad128
        | FrameAccess::PackedStore128 => {
            if matches!(slot.expand(), FrameStorageSlotId::ActivationBase) {
                return Err(Error::EncodedFormMismatch);
            }
        }
    }
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity()
        || alternative != (MachineAlternativeKey { family, variant: 0 })
    {
        return Err(Error::AlternativeMismatch);
    }
    let (data_or_addr, scratch) = match access {
        FrameAccess::Wide { .. } => {
            let &[vector] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            (vector, None)
        }
        FrameAccess::Address | FrameAccess::Load { .. } => {
            validate_gpr64_operands(physical, operands)?;
            let &[dst] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            (dst, None)
        }
        FrameAccess::Store { .. } => {
            validate_gpr64_operands(physical, operands)?;
            let &[value, scratch] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if value == scratch {
                return Err(Error::OperandCountMismatch);
            }
            (value, Some(scratch))
        }
        FrameAccess::FloatLoad64
        | FrameAccess::FloatStore64
        | FrameAccess::PackedLoad128
        | FrameAccess::PackedStore128 => {
            let &[vec_reg, scratch] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            resolve_xmm_128(physical, vec_reg)?;
            resolve_gpr64_code(physical, scratch)?;
            (vec_reg, Some(scratch))
        }
    };
    Ok(FrameRequest {
        access,
        constraint_key,
        data_or_addr,
        scratch,
        member_offset,
    })
}

fn check_activation_base(kind: Kind, displacement: i64, alignment_bytes: u16) -> Result<(), Error> {
    if matches!(
        kind,
        Kind::FrameAddress {
            slot, .. } if matches!(slot.expand(),FrameStorageSlotId::ActivationBase)
    ) && (displacement != 0 || alignment_bytes != 1)
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

fn fill_finish(
    physical: &ValidatedPhysicalRegisterModel,
    req: &FrameRequest,
    operands: &[RegisterViewId],
    alignment_bytes: u16,
    scratch: &mut super::super::X86_64SelectedFormScratch,
) -> Result<(), Error> {
    let catalog = crate::x86_64_register_constraint_catalog_for(physical);
    let constraint = catalog
        .constraint(req.constraint_key)
        .ok_or(Error::AlternativeMismatch)?;
    let stack_pointer = canonical_rsp_view_id(physical)?;
    let (reads, writes, memory, trap): (&[u16], &[u16], MemEff, Trap) = match req.access {
        FrameAccess::Address => (&[], &[0], MemEff::NoneV1, Trap::NeverV1),
        FrameAccess::Load { width } => (
            &[],
            &[0],
            MemEff::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: u16::from(width),
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::Store { width } => (
            &[0],
            &[1],
            MemEff::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: u16::from(width),
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::FloatLoad64 => (
            &[],
            &[0, 1],
            MemEff::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 8,
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::FloatStore64 => (
            &[0],
            &[1],
            MemEff::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 8,
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::Wide { width, load: true } => (
            &[],
            &[0],
            MemEff::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: u16::from(width),
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::Wide { width, load: false } => (
            &[0],
            &[],
            MemEff::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: u16::from(width),
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::PackedLoad128 => (
            &[],
            &[0, 1],
            MemEff::ReadFrameStorageV1 {
                stack_pointer,
                byte_count: 16,
            },
            Trap::MayArchitecturalFaultV1,
        ),
        FrameAccess::PackedStore128 => (
            &[0],
            &[1],
            MemEff::WriteFrameStorageV1 {
                stack_pointer,
                byte_count: 16,
            },
            Trap::MayArchitecturalFaultV1,
        ),
    };
    scratch.clear_effects();
    let footprint = &mut scratch.encoding.footprint;
    footprint.register_reads.extend(
        reads
            .iter()
            .map(|&operand_index| operands[usize::from(operand_index)]),
    );
    footprint.register_writes.extend(
        writes
            .iter()
            .map(|&operand_index| operands[usize::from(operand_index)]),
    );
    // Over-aligned frame addresses emit an `and` mask that clobbers RFLAGS;
    // unaligned (`alignment_bytes == 1`) accesses use `lea` or `[rsp + disp]`.
    footprint.writes_rflags = alignment_bytes != 1;
    footprint
        .encoded
        .external_operand_reads
        .extend_from_slice(reads);
    footprint
        .encoded
        .external_operand_writes
        .extend_from_slice(writes);
    footprint
        .encoded
        .implicit_unit_uses
        .extend_from_slice(&constraint.implicit_uses);
    footprint
        .encoded
        .implicit_unit_defs
        .extend_from_slice(&constraint.implicit_defs);
    footprint
        .encoded
        .implicit_unit_clobbers
        .extend_from_slice(&constraint.clobbers);
    footprint.encoded.memory = memory;
    footprint.encoded.trap = trap;
    Ok(())
}

pub fn encode_into(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    alignment_bytes: u16,
    scratch: &mut super::super::X86_64SelectedFormScratch,
) -> Result<(), Error> {
    check_activation_base(kind, displacement, alignment_bytes)?;
    let req = parse_request(physical, kind, alternative, operands)?;
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    let bytes = &mut scratch.encoding.bytes;
    bytes.clear();
    match req.access {
        FrameAccess::Wide { width, load } => {
            if alignment_bytes != 1 {
                return Err(Error::EncodedFormMismatch);
            }
            crate::frame_protocol::encode_frame_memory_signed_into(
                physical,
                req.data_or_addr,
                disp,
                width,
                load,
                bytes,
            )
            .map_err(|_| Error::EncodedFormMismatch)?;
        }
        FrameAccess::Address => {
            if alignment_bytes == 1 {
                crate::frame_protocol::encode_frame_address_signed_into(
                    physical,
                    req.data_or_addr,
                    disp,
                    bytes,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
            } else {
                let offset = u32::try_from(disp).map_err(|_| Error::EncodedFormMismatch)?;
                let address_bytes = crate::encode_x86_64_aligned_frame_address(
                    physical,
                    req.data_or_addr,
                    offset,
                    alignment_bytes,
                    req.member_offset,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
                bytes.extend_from_slice(&address_bytes);
            }
        }
        FrameAccess::Load { width } => {
            if alignment_bytes == 1 {
                crate::frame_protocol::encode_frame_memory_signed_into(
                    physical,
                    req.data_or_addr,
                    disp,
                    width,
                    true,
                    bytes,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
            } else {
                let offset = u32::try_from(disp).map_err(|_| Error::EncodedFormMismatch)?;
                let address_bytes = crate::encode_x86_64_aligned_frame_address(
                    physical,
                    req.data_or_addr,
                    offset,
                    alignment_bytes,
                    req.member_offset,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
                bytes.extend_from_slice(&address_bytes);
                bytes.extend_from_slice(
                    &crate::encode_x86_64_pointer_memory(
                        physical,
                        req.data_or_addr,
                        req.data_or_addr,
                        0,
                        width,
                        true,
                    )
                    .map_err(|_| Error::EncodedFormMismatch)?,
                );
            }
        }
        FrameAccess::Store { width } => {
            if alignment_bytes == 1 {
                crate::frame_protocol::encode_frame_memory_signed_into(
                    physical,
                    req.data_or_addr,
                    disp,
                    width,
                    false,
                    bytes,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
            } else {
                let address_scratch = req.scratch.expect("store carries address scratch");
                let offset = u32::try_from(disp).map_err(|_| Error::EncodedFormMismatch)?;
                let address_bytes = crate::encode_x86_64_aligned_frame_address(
                    physical,
                    address_scratch,
                    offset,
                    alignment_bytes,
                    req.member_offset,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
                bytes.extend_from_slice(&address_bytes);
                bytes.extend_from_slice(
                    &crate::encode_x86_64_pointer_memory(
                        physical,
                        req.data_or_addr,
                        address_scratch,
                        0,
                        width,
                        false,
                    )
                    .map_err(|_| Error::EncodedFormMismatch)?,
                );
            }
        }
        FrameAccess::FloatLoad64
        | FrameAccess::FloatStore64
        | FrameAccess::PackedLoad128
        | FrameAccess::PackedStore128 => {
            let (width, is_load) = match req.access {
                FrameAccess::FloatLoad64 => (8, true),
                FrameAccess::FloatStore64 => (8, false),
                FrameAccess::PackedLoad128 => (16, true),
                FrameAccess::PackedStore128 => (16, false),
                FrameAccess::Wide { .. }
                | FrameAccess::Address
                | FrameAccess::Load { .. }
                | FrameAccess::Store { .. } => {
                    unreachable!()
                }
            };
            if alignment_bytes == 1 {
                crate::frame_protocol::encode_frame_memory_signed_into(
                    physical,
                    req.data_or_addr,
                    disp,
                    width,
                    is_load,
                    bytes,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
            } else {
                let address_scratch = req.scratch.expect("packed frame access carries scratch");
                let offset = u32::try_from(disp).map_err(|_| Error::EncodedFormMismatch)?;
                let address_bytes = crate::encode_x86_64_aligned_frame_address(
                    physical,
                    address_scratch,
                    offset,
                    alignment_bytes,
                    req.member_offset,
                )
                .map_err(|_| Error::EncodedFormMismatch)?;
                bytes.extend_from_slice(&address_bytes);
                bytes.extend_from_slice(
                    &crate::encode_x86_64_pointer_memory(
                        physical,
                        req.data_or_addr,
                        address_scratch,
                        0,
                        width,
                        is_load,
                    )
                    .map_err(|_| Error::EncodedFormMismatch)?,
                );
            }
        }
    }
    fill_finish(physical, &req, operands, alignment_bytes, scratch)
}

pub fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    alignment_bytes: u16,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let mut scratch = super::super::X86_64SelectedFormScratch::new();
    encode_into(
        physical,
        kind,
        alternative,
        operands,
        displacement,
        alignment_bytes,
        &mut scratch,
    )?;
    Ok(scratch.clone_validated())
}

pub fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    alignment_bytes: u16,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let encoded = encode(
        physical,
        kind,
        alternative,
        operands,
        displacement,
        alignment_bytes,
    )?;
    if encoded.bytes != bytes {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(encoded)
}
