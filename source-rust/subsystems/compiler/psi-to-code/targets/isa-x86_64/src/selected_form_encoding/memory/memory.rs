// Dispatches x86-64 memory-family selected forms to their byte encoders and
// exact-byte validators: ordinary pointer loads/stores/address offsets, fused
// memory-ALU operations (`CompareMemI64`, `CompareMemI64Immediate`,
// `AddMemI64`), stack-frame accesses (`frame`), floating-control save/restore,
// byte-by-byte packed 3/5/6/7-byte accesses (`packed`), and SIB-indexed
// accesses (`indexed`).
//
// `AccessorScalarAccess` forms normalize directly to their underlying ordinary
// load/store kind before dispatch so they share the exact same encoding and
// footprint rules.

use super::emit::{append_base_displacement, modrm, rex, rex64, rr64};
use super::request_validation::{guard_canonical, resolve_exact_gpr64_codes, resolve_gpr64_code};
use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use selected_instructions::FrameStorageSlotId;

pub(super) mod frame;

mod indexed;

mod packed;

fn accessor_scalar_target(
    kind: Kind,
    alternative: MachineAlternativeKey,
) -> Result<Option<(Kind, MachineAlternativeKey)>, Error> {
    let Kind::AccessorScalarAccess {
        form, byte_offset, ..
    } = kind
    else {
        return Ok(None);
    };
    if alternative
        != (MachineAlternativeKey {
            family: Family::AccessorScalarAccess(form),
            variant: 0,
        })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let ordinary = form
        .ordinary_kind(byte_offset)
        .ok_or(Error::EncodedFormMismatch)?;
    let family = form
        .ordinary_semantic()
        .ok_or(Error::EncodedFormMismatch)?
        .into();
    Ok(Some((
        ordinary,
        MachineAlternativeKey { family, variant: 0 },
    )))
}

fn store_width(kind: Kind) -> Result<u8, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::Store {
            byte_size: w @ (1 | 2 | 4 | 8),
            ..
        } => Ok(w),
        Kind::Store { .. } => Err(Error::EncodedFormMismatch),
        Kind::Load8 { .. } => Ok(1),
        Kind::Load16 { .. } => Ok(2),
        Kind::Load32 { .. } => Ok(4),
        Kind::Load64 { .. } | Kind::AddressOffset { .. } => Ok(8),
        _ => Err(Error::AlternativeMismatch),
    }
}

fn ordinary_request_into(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    scratch: &mut super::X86_64SelectedFormScratch,
) -> Result<(), Error> {
    if matches!(
        kind,
        Kind::Store64 {
            slot, .. } if matches!(slot.expand(),FrameStorageSlotId::Incoming {..})
    ) {
        return Err(Error::EncodedFormMismatch);
    }
    guard_canonical(physical)?;
    let width = store_width(kind)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (family, opcode, key) = match kind {
        Kind::Store { .. } => (
            Family::Store,
            if width == 1 { 0x88 } else { 0x89 },
            crate::X86_64_STORE,
        ),
        Kind::AddressOffset { .. } => (Family::AddressOffset, 0x8d, crate::X86_64_ADDRESS_OFFSET),
        Kind::Load8 { .. } => (Family::Load8, 0xb6, crate::X86_64_LOAD8),
        Kind::Load16 { .. } => (Family::Load16, 0xb7, crate::X86_64_LOAD16),
        Kind::Load32 { .. } => (Family::Load32, 0x8b, crate::X86_64_LOAD32),
        Kind::Load64 { .. } => (Family::Load64, 0x8b, crate::X86_64_LOAD64),
        _ => return Err(Error::AlternativeMismatch),
    };
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    let [mut base, reg] = resolve_exact_gpr64_codes::<2>(physical, operands)?;
    if matches!(
        kind,
        selected_instructions::load_width_triple_pattern!(byte_offset, ..)
            | Kind::Load64 { byte_offset }
            | Kind::Store { byte_offset, .. }
            | Kind::AddressOffset { byte_offset }
            if i64::from(byte_offset) != displacement
    ) {
        return Err(Error::EncodedFormMismatch);
    }
    let narrow_load = matches!(kind, Kind::Load8 { .. } | Kind::Load16 { .. });
    scratch.encoding.bytes.clear();
    let bytes = &mut scratch.encoding.bytes;
    // AddressOffset carries a u32 byte offset, but LEA sign-extends disp32.
    // Accumulate full positive steps in the destination, preserving flags
    // and the original register footprint even when base and result alias.
    let mut displacement = displacement;
    if matches!(kind, Kind::AddressOffset { .. }) {
        while displacement > i64::from(i32::MAX) {
            bytes.extend([rex64(reg, 0, base), opcode]);
            append_base_displacement(bytes, reg, base, i32::MAX);
            base = reg;
            displacement -= i64::from(i32::MAX);
        }
    }
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    if width == 2 && !narrow_load {
        bytes.push(0x66);
    }
    let rex_byte = rex(width == 8, reg, 0, base);
    // 8-bit stores (`mov [base+disp], r8`) require a bare `0x40` REX prefix for
    // register codes 4..7 so we encode `spl`/`bpl`/`sil`/`dil` instead of `ah`/`ch`/`dh`/`bh`.
    if rex_byte != 0x40 || (width == 1 && !narrow_load && reg >= 4) {
        bytes.push(rex_byte);
    }
    if narrow_load {
        bytes.push(0x0f);
    }
    bytes.push(opcode);
    append_base_displacement(bytes, reg, base, disp);

    let catalog = crate::x86_64_register_constraint_catalog_for(physical);
    let constraint = catalog
        .constraint(key)
        .expect("canonical memory constraint");
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (reads, writes, memory, trap): (&[u16], &[u16], MemEff, Trap) = match kind {
        Kind::Store { .. } => (
            &[0u16, 1],
            &[],
            MemEff::WritePointerV1 { pointer_operand: 0 },
            Trap::MayArchitecturalFaultV1,
        ),
        Kind::AddressOffset { .. } => (&[0], &[1], MemEff::NoneV1, Trap::NeverV1),
        _ => (
            &[0],
            &[1],
            MemEff::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: u16::from(width),
            },
            Trap::MayArchitecturalFaultV1,
        ),
    };
    scratch.clear_effects();
    let footprint = &mut scratch.encoding.footprint;
    footprint.register_reads.extend(
        reads
            .iter()
            .map(|&operand_index| operands[operand_index as usize]),
    );
    footprint.register_writes.extend(
        writes
            .iter()
            .map(|&operand_index| operands[operand_index as usize]),
    );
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

fn mem_alu_request(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<Option<(Vec<u8>, X86_64SelectedFormFootprint)>, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let matched = match kind {
        Kind::CompareMemI64 { byte_offset, .. } => {
            if i64::from(byte_offset) != displacement {
                return Err(Error::EncodedFormMismatch);
            }
            Some((Family::CompareMemI64, crate::X86_64_COMPARE_MEM_I64, 2))
        }
        Kind::CompareMemI64Immediate {
            byte_offset,
            byte_size: byte_size @ (1 | 8),
            ..
        } => {
            if i64::from(byte_offset) != displacement {
                return Err(Error::EncodedFormMismatch);
            }
            let family = if byte_size == 1 {
                Family::CompareMemByteImmediate
            } else {
                Family::CompareMemI64Immediate
            };
            Some((family, crate::X86_64_COMPARE_MEM_I64_IMMEDIATE, 1))
        }
        Kind::CompareMemI64Immediate { .. } => return Err(Error::EncodedFormMismatch),
        Kind::AddMemI64 { byte_offset } => {
            if i64::from(byte_offset) != displacement {
                return Err(Error::EncodedFormMismatch);
            }
            Some((Family::AddMemI64, crate::X86_64_ADD_MEM_I64, 3))
        }
        _ => None,
    };
    let Some((family, key, expected_ops)) = matched else {
        return Ok(None);
    };
    let disp = i32::try_from(displacement).map_err(|_| Error::MemoryDisplacementOutsideI32)?;
    guard_canonical(physical)?;
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    if operands.len() != expected_ops {
        return Err(Error::OperandCountMismatch);
    }
    let mut registers = [0u8; 3];
    for (slot_index, &operand_id) in operands.iter().enumerate() {
        registers[slot_index] = resolve_gpr64_code(physical, operand_id)?;
    }
    let mut bytes = Vec::with_capacity(12);
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (reads, writes, pointer_operand, byte_count) = match kind {
        Kind::CompareMemI64 { mem_on_left, .. } => {
            let (register, base) = (registers[0], registers[1]);
            bytes.extend([
                rex64(register, 0, base),
                if mem_on_left { 0x39 } else { 0x3b },
            ]);
            append_base_displacement(&mut bytes, register, base, disp);
            (vec![0u16, 1], Vec::new(), 1u16, 8u16)
        }
        Kind::CompareMemI64Immediate {
            immediate,
            byte_size,
            ..
        } => {
            let base = registers[0];
            if byte_size == 1 {
                let imm8: u8 = match immediate.into_integer_value() {
                    semantic_vocabulary::IntegerValue::Signed(value) => {
                        u8::try_from(value).map_err(|_| Error::EncodedFormMismatch)?
                    }
                    semantic_vocabulary::IntegerValue::Unsigned(value) => {
                        u8::try_from(value).map_err(|_| Error::EncodedFormMismatch)?
                    }
                };
                let rex_b = rex(false, 0, 0, base);
                if rex_b != 0x40 {
                    bytes.push(rex_b);
                }
                bytes.push(0x80);
                append_base_displacement(&mut bytes, 7, base, disp);
                bytes.push(imm8);
            } else {
                let imm64: i64 = match immediate.into_integer_value() {
                    semantic_vocabulary::IntegerValue::Signed(value) => {
                        i64::try_from(value).map_err(|_| Error::EncodedFormMismatch)?
                    }
                    semantic_vocabulary::IntegerValue::Unsigned(value) => {
                        if value <= u128::from(i64::MAX as u64) {
                            value as i64
                        } else {
                            let bits =
                                u64::try_from(value).map_err(|_| Error::EncodedFormMismatch)?;
                            bits as i64
                        }
                    }
                };
                let imm32 = i32::try_from(imm64).map_err(|_| Error::EncodedFormMismatch)?;
                bytes.push(rex64(0, 0, base));
                if let Ok(imm8) = i8::try_from(imm32) {
                    bytes.push(0x83);
                    append_base_displacement(&mut bytes, 7, base, disp);
                    bytes.push(imm8 as u8);
                } else {
                    bytes.push(0x81);
                    append_base_displacement(&mut bytes, 7, base, disp);
                    bytes.extend(imm32.to_le_bytes());
                }
            }
            (vec![0u16], Vec::new(), 0u16, u16::from(byte_size))
        }
        Kind::AddMemI64 { .. } => {
            let (accumulator, base, destination) = (registers[0], registers[1], registers[2]);
            if destination == accumulator {
                bytes.extend([rex64(destination, 0, base), 0x03]);
                append_base_displacement(&mut bytes, destination, base, disp);
            } else if destination != base {
                rr64(&mut bytes, 0x89, accumulator, destination);
                bytes.extend([rex64(destination, 0, base), 0x03]);
                append_base_displacement(&mut bytes, destination, base, disp);
            } else {
                // `destination == base`: load `[base + disp]` first so we do not
                // clobber the base pointer before reading memory.
                bytes.extend([rex64(destination, 0, base), 0x8b]);
                append_base_displacement(&mut bytes, destination, base, disp);
                rr64(&mut bytes, 0x01, accumulator, destination);
            }
            (vec![0u16, 1], vec![2u16], 1u16, 8u16)
        }
        _ => unreachable!(),
    };
    let catalog = crate::x86_64_register_constraint_catalog_for(physical);
    let constraint = catalog
        .constraint(key)
        .expect("canonical memory-ALU constraint");
    let footprint = X86_64SelectedFormFootprint {
        register_reads: reads
            .iter()
            .map(|&operand_index| operands[operand_index as usize])
            .collect(),
        register_writes: writes
            .iter()
            .map(|&operand_index| operands[operand_index as usize])
            .collect(),
        writes_rflags: true,
        encoded: MachineEncodedEffects {
            external_operand_reads: reads,
            external_operand_writes: writes,
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: constraint.implicit_uses.clone(),
            implicit_unit_defs: constraint.implicit_defs.clone(),
            implicit_unit_clobbers: constraint.clobbers.clone(),
            memory: MemEff::ReadPointerV1 {
                pointer_operand,
                byte_count,
            },
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: Trap::MayArchitecturalFaultV1,
            control: MachineEncodedControlEffect::FallThroughV1,
        },
    };
    Ok(Some((bytes, footprint)))
}

pub fn encode_x86_64_selected_memory_form_into(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    scratch: &mut super::X86_64SelectedFormScratch,
) -> Result<(), Error> {
    if let Some((ord, alt)) = accessor_scalar_target(kind, alternative)? {
        return encode_x86_64_selected_memory_form_into(
            physical,
            ord,
            alt,
            operands,
            displacement,
            scratch,
        );
    }
    if matches!(
        kind,
        Kind::Store64 { .. }
            | Kind::FrameAddress { .. }
            | Kind::Load8Frame { .. }
            | Kind::Load16Frame { .. }
            | Kind::Load32Frame { .. }
            | Kind::Load64Frame { .. }
            | Kind::Store8Frame { .. }
            | Kind::Store16Frame { .. }
            | Kind::Store32Frame { .. }
            | Kind::PackedLoad256Frame { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedLoad128Frame { .. }
            | Kind::PackedStore256Frame { .. }
            | Kind::PackedStore512Frame { .. }
            | Kind::PackedStore128Frame { .. }
            | Kind::LoadFloat64Frame { .. }
            | Kind::StoreFloat64Frame { .. }
    ) {
        return frame::encode_into(
            physical,
            kind,
            alternative,
            operands,
            displacement,
            1,
            scratch,
        );
    }
    if matches!(
        kind,
        Kind::SaveFloatingControl { .. } | Kind::RestoreFloatingControl { .. }
    ) {
        scratch.assign_from_validated(
            super::floating_control::encode_x86_64_selected_floating_control_form(
                physical,
                kind,
                alternative,
                operands,
                displacement,
            )?,
        );
        return Ok(());
    }
    if matches!(kind, Kind::LoadPacked { .. } | Kind::StorePacked { .. }) {
        scratch.assign_from_validated(packed::encode(
            physical,
            kind,
            alternative,
            operands,
            displacement,
        )?);
        return Ok(());
    }
    if kind.is_indexed_load() || matches!(kind, Kind::StoreIndexed { .. }) {
        scratch.assign_from_validated(indexed::encode(
            physical,
            kind,
            alternative,
            operands,
            displacement,
        )?);
        return Ok(());
    }
    if let Some((bytes, footprint)) =
        mem_alu_request(physical, kind, alternative, operands, displacement)?
    {
        scratch.assign_from_validated(ValidatedX86_64SelectedFormEncoding { bytes, footprint });
        return Ok(());
    }
    ordinary_request_into(physical, kind, alternative, operands, displacement, scratch)
}

pub fn encode_x86_64_selected_memory_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let mut scratch = super::X86_64SelectedFormScratch::new();
    encode_x86_64_selected_memory_form_into(
        physical,
        kind,
        alternative,
        operands,
        displacement,
        &mut scratch,
    )?;
    Ok(scratch.clone_validated())
}

pub fn validate_x86_64_selected_memory_form(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    if let Some((ord, alt)) = accessor_scalar_target(kind, alternative)? {
        return validate_x86_64_selected_memory_form(
            physical,
            ord,
            alt,
            operands,
            displacement,
            bytes,
        );
    }
    if matches!(
        kind,
        Kind::Store64 { .. }
            | Kind::FrameAddress { .. }
            | Kind::Load8Frame { .. }
            | Kind::Load16Frame { .. }
            | Kind::Load32Frame { .. }
            | Kind::Load64Frame { .. }
            | Kind::Store8Frame { .. }
            | Kind::Store16Frame { .. }
            | Kind::Store32Frame { .. }
            | Kind::PackedLoad256Frame { .. }
            | Kind::PackedLoad512Frame { .. }
            | Kind::PackedLoad128Frame { .. }
            | Kind::PackedStore256Frame { .. }
            | Kind::PackedStore512Frame { .. }
            | Kind::PackedStore128Frame { .. }
            | Kind::LoadFloat64Frame { .. }
            | Kind::StoreFloat64Frame { .. }
    ) {
        return frame::validate(
            physical,
            kind,
            alternative,
            operands,
            displacement,
            1,
            bytes,
        );
    }
    if matches!(
        kind,
        Kind::SaveFloatingControl { .. } | Kind::RestoreFloatingControl { .. }
    ) {
        return super::floating_control::validate_x86_64_selected_floating_control_form(
            physical,
            kind,
            alternative,
            operands,
            displacement,
            bytes,
        );
    }
    if matches!(kind, Kind::LoadPacked { .. } | Kind::StorePacked { .. }) {
        return packed::validate(physical, kind, alternative, operands, displacement, bytes);
    }
    if kind.is_indexed_load() || matches!(kind, Kind::StoreIndexed { .. }) {
        return indexed::validate(physical, kind, alternative, operands, displacement, bytes);
    }
    if let Some((expected, footprint)) =
        mem_alu_request(physical, kind, alternative, operands, displacement)?
    {
        if bytes.len() != expected.len() {
            return Err(Error::MalformedEncoding);
        }
        if bytes != expected {
            return Err(Error::EncodedFormMismatch);
        }
        return Ok(ValidatedX86_64SelectedFormEncoding {
            bytes: expected,
            footprint,
        });
    }
    let mut scratch = super::X86_64SelectedFormScratch::new();
    ordinary_request_into(
        physical,
        kind,
        alternative,
        operands,
        displacement,
        &mut scratch,
    )?;
    let validated = scratch.clone_validated();
    let expected = validated.bytes;
    let footprint = validated.footprint;
    if bytes.len() != expected.len() {
        return Err(Error::MalformedEncoding);
    }
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: expected,
        footprint,
    })
}
