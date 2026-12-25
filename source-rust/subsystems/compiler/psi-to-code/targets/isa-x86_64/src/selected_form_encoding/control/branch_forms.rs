// Encodes and validates x86-64 near (`rel32`) and short (`rel8`) conditional branch forms.

use super::super::scalar_forms::footprint;
use super::super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error,
};

#[derive(Clone, Copy)]
struct BranchSpec {
    family: Family,
    kind: Kind,
    cc: u8, // Low 4-bit x86 condition nibble (`0x70 | cc` for short `jcc`, `0x0f 0x80 | cc` for near).
    variants: u32, // 1 when near/short have separate entry points; 2 when variant 0 = near and variant 1 = short.
}

const NONZERO: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchNonZero,
    kind: Kind::ConditionalBranchNonZero,
    cc: 0x5,
    variants: 1,
};
const ZERO: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchZero,
    kind: Kind::ConditionalBranchZero,
    cc: 0x4,
    variants: 1,
};
const U64_LT: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchU64LessThan,
    kind: Kind::ConditionalBranchU64LessThan,
    cc: 0x2,
    variants: 2,
};
const I64_LT: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchI64LessThan,
    kind: Kind::ConditionalBranchI64LessThan,
    cc: 0xc,
    variants: 2,
};
const U64_GE: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchU64GreaterOrEqual,
    kind: Kind::ConditionalBranchU64GreaterOrEqual,
    cc: 0x3,
    variants: 2,
};
const I64_GE: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchI64GreaterOrEqual,
    kind: Kind::ConditionalBranchI64GreaterOrEqual,
    cc: 0xd,
    variants: 2,
};
const U64_LE: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchU64LessOrEqual,
    kind: Kind::ConditionalBranchU64LessOrEqual,
    cc: 0x6,
    variants: 2,
};
const U64_GT: BranchSpec = BranchSpec {
    family: Family::ConditionalBranchU64GreaterThan,
    kind: Kind::ConditionalBranchU64GreaterThan,
    cc: 0x7,
    variants: 2,
};

#[derive(Clone, Copy)]
enum Width {
    Near,
    Short,
    Variant,
}

fn request(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    spec: BranchSpec,
    width: Width,
    disp: i64,
) -> Result<([u8; 6], usize), Error> {
    super::super::request_validation::guard_canonical(physical)?;
    if alternative.family != spec.family || alternative.variant >= spec.variants {
        return Err(Error::AlternativeMismatch);
    }
    let near = match width {
        Width::Near => true,
        Width::Short => false,
        Width::Variant => alternative.variant == 0,
    };
    if near {
        let displacement_i32 =
            i32::try_from(disp).map_err(|_| Error::BranchDisplacementOutsideI32)?;
        let [b0, b1, b2, b3] = displacement_i32.to_le_bytes();
        Ok(([0x0f, 0x80 | spec.cc, b0, b1, b2, b3], 6))
    } else {
        let displacement_i8 = i8::try_from(disp).map_err(|_| Error::BranchDisplacementOutsideI8)?;
        Ok(([0x70 | spec.cc, displacement_i8 as u8, 0, 0, 0, 0], 2))
    }
}

fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    spec: BranchSpec,
    width: Width,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (buffer, len) = request(physical, alternative, spec, width, disp)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: buffer[..len].to_vec(),
        footprint: footprint(spec.kind, alternative, &[]),
    })
}

fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    spec: BranchSpec,
    width: Width,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (buffer, len) = request(physical, alternative, spec, width, disp)?;
    let expected = &buffer[..len];
    let prefix_len = len - if len == 6 { 4 } else { 1 };
    // Distinguish opcode/length errors (`MalformedEncoding`) from displacement mismatches (`EncodedFormMismatch`).
    if bytes.len() != len || bytes[..prefix_len] != expected[..prefix_len] {
        return Err(Error::MalformedEncoding);
    }
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: footprint(spec.kind, alternative, &[]),
    })
}

pub fn encode_x86_64_selected_nonzero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, NONZERO, Width::Near, disp)
}

pub fn validate_x86_64_selected_nonzero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, NONZERO, Width::Near, disp, bytes)
}

pub fn encode_x86_64_selected_short_nonzero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, NONZERO, Width::Short, disp)
}

pub fn validate_x86_64_selected_short_nonzero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, NONZERO, Width::Short, disp, bytes)
}

pub fn encode_x86_64_selected_zero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, ZERO, Width::Near, disp)
}

pub fn validate_x86_64_selected_zero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, ZERO, Width::Near, disp, bytes)
}

pub fn encode_x86_64_selected_short_zero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, ZERO, Width::Short, disp)
}

pub fn validate_x86_64_selected_short_zero_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, ZERO, Width::Short, disp, bytes)
}

pub fn encode_x86_64_selected_u64_less_than_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, U64_LT, Width::Variant, disp)
}

pub fn validate_x86_64_selected_u64_less_than_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, U64_LT, Width::Variant, disp, bytes)
}

pub fn encode_x86_64_selected_i64_less_than_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, I64_LT, Width::Variant, disp)
}

pub fn validate_x86_64_selected_i64_less_than_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, I64_LT, Width::Variant, disp, bytes)
}

pub fn encode_x86_64_selected_u64_greater_or_equal_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, U64_GE, Width::Variant, disp)
}

pub fn validate_x86_64_selected_u64_greater_or_equal_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, U64_GE, Width::Variant, disp, bytes)
}

pub fn encode_x86_64_selected_i64_greater_or_equal_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, I64_GE, Width::Variant, disp)
}

pub fn validate_x86_64_selected_i64_greater_or_equal_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, I64_GE, Width::Variant, disp, bytes)
}

pub fn encode_x86_64_selected_u64_less_or_equal_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, U64_LE, Width::Variant, disp)
}

pub fn validate_x86_64_selected_u64_less_or_equal_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, U64_LE, Width::Variant, disp, bytes)
}

pub fn encode_x86_64_selected_u64_greater_than_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    encode(physical, alternative, U64_GT, Width::Variant, disp)
}

pub fn validate_x86_64_selected_u64_greater_than_branch_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    disp: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    validate(physical, alternative, U64_GT, Width::Variant, disp, bytes)
}
