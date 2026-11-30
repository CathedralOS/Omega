use super::super::selected_forms::resolve_registers;
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::immediate_offset::address_words;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    LocalStorageSlotId, MachineAlternativeFamily as Fam, MachineAlternativeKey,
    SelectedInstructionKind as Kind,
};
use target::NativeTarget;
pub(crate) use target_aarch64::form_effects::hosted_write_byte::effects;
pub use target_aarch64::inspection::{
    aarch64_hosted_write_byte_i32_byte_count, decode_aarch64_selected_hosted_write_byte_i32,
};

pub fn encode_aarch64_selected_hosted_write_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
) -> Result<Encoded, Error> {
    let Ok(disp) = u32::try_from(displacement) else {
        return Err(Error::EncodedFormMismatch);
    };
    if ![NativeTarget::linux_arm64(), NativeTarget::macos_arm64()].contains(&target)
        || physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
        || !matches!(
            kind,
            Kind::HostedWriteByteI32 {
                slot: LocalStorageSlotId::Boundary { .. }
            }
        )
        || alternative
            != (MachineAlternativeKey {
                family: Fam::HostedWriteByteI32,
                variant: 0,
            })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let regs = resolve_registers(physical, operands)?;
    let [reg] = regs.as_slice() else {
        return Err(Error::EncodedFormMismatch);
    };
    let mut words = if disp <= 4095 {
        vec![
            enc::ldst_imm(0x3900_0000, *reg, 31, disp),
            enc::movz(0, 1, 0),
            enc::rri12(0x9100_0000, 1, 31, disp as u16),
            enc::movz(2, 1, 0),
        ]
    } else {
        let mut w = vec![0x2a00_03e2 | (u32::from(*reg) << 16)];
        w.extend(address_words(1, 31, u64::from(disp)));
        w.extend([0x3900_0022, enc::movz(0, 1, 0), enc::movz(2, 1, 0)]);
        w
    };
    if target == NativeTarget::macos_arm64() {
        words.extend([
            0xd280_0090,
            enc::SVC_80,
            0x5400_0062,
            0xf100_041f,
            0x5400_0040,
            enc::BRK_0,
        ]);
    } else {
        words.extend([
            0xd280_0808,
            enc::SVC_0,
            0xf100_001f,
            0x5400_004c,
            enc::BRK_0,
        ]);
    }
    Ok(Encoded {
        bytes: enc::to_bytes(&words),
        footprint: Footprint {
            register_reads: operands.to_vec(),
            register_writes: Vec::new(),
            writes_nzcv: true,
            encoded: effects(target),
        },
    })
}

pub fn validate_aarch64_selected_hosted_write_byte_form(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    displacement: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_hosted_write_byte_form(
        target,
        physical,
        kind,
        alternative,
        operands,
        displacement,
    )?;
    if bytes != expected.bytes.as_slice() {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(expected)
}
