// Encodes and validates AArch64 conditional branches (`b.cond`, `cbz`/`cbnz`,
// and fused `cbnz`) in both single-word `imm19` and widened `imm26` pair forms.

use super::super::selected_forms::{footprint, resolve_gpr64};
use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use crate::aarch64_physical_register_model_ref;
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, SelectedInstructionKind as Kind,
};

// Signed 19-bit instruction-word displacement range (±1 MiB) for `b.cond` and `cbz`/`cbnz`.
pub const AARCH64_CONDITIONAL_BRANCH_BYTE_REACH: std::ops::Range<i64> = -(1 << 20)..(1 << 20);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64ConditionalBranchForm {
    CanonicalWordV1, // Single 4-byte `b.cond` / `cbz` / `cbnz` (requires `imm19` reach).
    WidenedPairV1,   // Inverted branch over `+2` words followed by 4-byte `b imm26` (±128 MiB).
}

fn arm(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
) -> Result<(u8, u8, Kind), Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match family {
        Fam::ConditionalBranchNonZero => Ok((enc::NE, enc::EQ, Kind::ConditionalBranchNonZero)),
        Fam::ConditionalBranchZero => Ok((enc::EQ, enc::NE, Kind::ConditionalBranchZero)),
        Fam::ConditionalBranchU64LessThan => {
            Ok((enc::LO, enc::HS, Kind::ConditionalBranchU64LessThan))
        }
        Fam::ConditionalBranchI64LessThan => {
            Ok((enc::LT, enc::GE, Kind::ConditionalBranchI64LessThan))
        }
        Fam::ConditionalBranchU64GreaterOrEqual => {
            Ok((enc::HS, enc::LO, Kind::ConditionalBranchU64GreaterOrEqual))
        }
        Fam::ConditionalBranchI64GreaterOrEqual => {
            Ok((enc::GE, enc::LT, Kind::ConditionalBranchI64GreaterOrEqual))
        }
        Fam::ConditionalBranchU64LessOrEqual => {
            Ok((enc::LS, enc::HI, Kind::ConditionalBranchU64LessOrEqual))
        }
        Fam::ConditionalBranchU64GreaterThan => {
            Ok((enc::HI, enc::LS, Kind::ConditionalBranchU64GreaterThan))
        }
        _ => Err(Error::AlternativeMismatch),
    }
}

fn imm19_words(disp: i64) -> Result<i32, Error> {
    if disp % 4 != 0 {
        return Err(Error::BranchDisplacementMisaligned);
    }
    if !AARCH64_CONDITIONAL_BRANCH_BYTE_REACH.contains(&disp) {
        return Err(Error::BranchDisplacementOutsideImm19);
    }
    Ok((disp / 4) as i32)
}

// In `WidenedPairV1`, `disp` is measured from the first word (the inverted
// conditional skip), so the trailing `b` starts 4 bytes (1 word) later and
// subtracts 1 from `disp / 4`.
fn widened_imm26_words(disp: i64) -> Result<i32, Error> {
    if disp % 4 != 0 {
        return Err(Error::BranchDisplacementMisaligned);
    }
    let words = disp / 4 - 1;
    if !(-(1_i64 << 25)..(1_i64 << 25)).contains(&words) {
        return Err(Error::BranchDisplacementOutsideImm26);
    }
    Ok(words as i32)
}

pub fn encode_aarch64_selected_conditional_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    form: Aarch64ConditionalBranchForm,
    byte_displacement_from_instruction: i64,
) -> Result<Encoded, Error> {
    let (cond, inv, kind) = arm(physical, alternative, family)?;
    let bytes = match form {
        Aarch64ConditionalBranchForm::CanonicalWordV1 => {
            enc::b_cond(cond, imm19_words(byte_displacement_from_instruction)?)
                .to_le_bytes()
                .to_vec()
        }
        Aarch64ConditionalBranchForm::WidenedPairV1 => {
            let words = [
                enc::b_cond(inv, 2),
                enc::b(widened_imm26_words(byte_displacement_from_instruction)?),
            ];
            enc::to_bytes(&words)
        }
    };
    Ok(Encoded {
        bytes,
        footprint: footprint(kind, &[]),
    })
}

pub fn validate_aarch64_selected_conditional_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    form: Aarch64ConditionalBranchForm,
    byte_displacement_from_instruction: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_conditional_branch_form(
        physical,
        alternative,
        family,
        form,
        byte_displacement_from_instruction,
    )?;
    enc::check_bytes(bytes, &expected.bytes)?;
    Ok(expected)
}

pub fn encode_aarch64_selected_branch_if_zero_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    form: Aarch64ConditionalBranchForm,
    source: RegisterViewId,
    byte_displacement_from_instruction: i64,
) -> Result<Encoded, Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let branch_on_zero = match family {
        Fam::BranchIfZeroI64 => true,
        Fam::BranchIfNonZeroI64 => false,
        _ => return Err(Error::AlternativeMismatch),
    };
    let register = resolve_gpr64(physical, source)?;
    let bytes = match form {
        Aarch64ConditionalBranchForm::CanonicalWordV1 => {
            let words = imm19_words(byte_displacement_from_instruction)?;
            let word = if branch_on_zero {
                enc::cbz(register, words)
            } else {
                enc::cbnz(register, words)
            };
            word.to_le_bytes().to_vec()
        }
        Aarch64ConditionalBranchForm::WidenedPairV1 => {
            let skip = if branch_on_zero {
                enc::cbnz(register, 2)
            } else {
                enc::cbz(register, 2)
            };
            let words = [
                skip,
                enc::b(widened_imm26_words(byte_displacement_from_instruction)?),
            ];
            enc::to_bytes(&words)
        }
    };
    let pc = aarch64_physical_register_model_ref()
        .view_named("pc")
        .unwrap()
        .units
        .clone();
    Ok(Encoded {
        bytes,
        footprint: Footprint {
            register_reads: vec![source],
            register_writes: vec![],
            writes_nzcv: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: vec![0],
                external_operand_writes: vec![],
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: pc.clone(),
                implicit_unit_defs: pc,
                implicit_unit_clobbers: vec![],
                memory: MachineEncodedMemoryEffect::NoneV1,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
            },
        },
    })
}

pub fn validate_aarch64_selected_branch_if_zero_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    form: Aarch64ConditionalBranchForm,
    source: RegisterViewId,
    byte_displacement_from_instruction: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_selected_branch_if_zero_form(
        physical,
        alternative,
        family,
        form,
        source,
        byte_displacement_from_instruction,
    )?;
    enc::check_bytes(bytes, &expected.bytes)?;
    Ok(expected)
}

pub fn encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
    physical: &ValidatedPhysicalRegisterModel,
    source: RegisterViewId,
    byte_displacement_from_instruction: i64,
) -> Result<Encoded, Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let register = resolve_gpr64(physical, source)?;
    let words = imm19_words(byte_displacement_from_instruction)?;
    let pc = aarch64_physical_register_model_ref()
        .view_named("pc")
        .unwrap()
        .units
        .clone();
    Ok(Encoded {
        bytes: enc::cbnz(register, words).to_le_bytes().to_vec(),
        footprint: Footprint {
            register_reads: vec![source],
            register_writes: vec![],
            writes_nzcv: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: vec![],
                external_operand_writes: vec![],
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: pc.clone(),
                implicit_unit_defs: pc,
                implicit_unit_clobbers: vec![],
                memory: MachineEncodedMemoryEffect::NoneV1,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::ConditionalRelativeBranchV1,
            },
        },
    })
}

pub fn validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
    physical: &ValidatedPhysicalRegisterModel,
    source: RegisterViewId,
    byte_displacement_from_instruction: i64,
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let expected = encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
        physical,
        source,
        byte_displacement_from_instruction,
    )?;
    enc::check_bytes(bytes, &expected.bytes)?;
    Ok(expected)
}
