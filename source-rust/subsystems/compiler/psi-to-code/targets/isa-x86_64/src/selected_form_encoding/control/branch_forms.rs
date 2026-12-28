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
    condition_code: u8, // Low 4-bit x86 condition nibble (`0x70 | cc` for short `jcc`, `0x0f 0x80 | cc` for near).
    variants: u32, // 1 when near/short have separate entry points; 2 when variant 0 = near and variant 1 = short.
}

const fn branch_spec(family: Family, kind: Kind, condition_code: u8, variants: u32) -> BranchSpec {
    BranchSpec {
        family,
        kind,
        condition_code,
        variants,
    }
}

const NONZERO: BranchSpec = branch_spec(
    Family::ConditionalBranchNonZero,
    Kind::ConditionalBranchNonZero,
    0x5,
    1,
);
const ZERO: BranchSpec = branch_spec(
    Family::ConditionalBranchZero,
    Kind::ConditionalBranchZero,
    0x4,
    1,
);
const U64_LT: BranchSpec = branch_spec(
    Family::ConditionalBranchU64LessThan,
    Kind::ConditionalBranchU64LessThan,
    0x2,
    2,
);
const I64_LT: BranchSpec = branch_spec(
    Family::ConditionalBranchI64LessThan,
    Kind::ConditionalBranchI64LessThan,
    0xc,
    2,
);
const U64_GE: BranchSpec = branch_spec(
    Family::ConditionalBranchU64GreaterOrEqual,
    Kind::ConditionalBranchU64GreaterOrEqual,
    0x3,
    2,
);
const I64_GE: BranchSpec = branch_spec(
    Family::ConditionalBranchI64GreaterOrEqual,
    Kind::ConditionalBranchI64GreaterOrEqual,
    0xd,
    2,
);
const U64_LE: BranchSpec = branch_spec(
    Family::ConditionalBranchU64LessOrEqual,
    Kind::ConditionalBranchU64LessOrEqual,
    0x6,
    2,
);
const U64_GT: BranchSpec = branch_spec(
    Family::ConditionalBranchU64GreaterThan,
    Kind::ConditionalBranchU64GreaterThan,
    0x7,
    2,
);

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
    displacement: i64,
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
            i32::try_from(displacement).map_err(|_| Error::BranchDisplacementOutsideI32)?;
        let [b0, b1, b2, b3] = displacement_i32.to_le_bytes();
        Ok(([0x0f, 0x80 | spec.condition_code, b0, b1, b2, b3], 6))
    } else {
        let displacement_i8 =
            i8::try_from(displacement).map_err(|_| Error::BranchDisplacementOutsideI8)?;
        Ok((
            [
                0x70 | spec.condition_code,
                displacement_i8 as u8,
                0,
                0,
                0,
                0,
            ],
            2,
        ))
    }
}

fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    spec: BranchSpec,
    width: Width,
    displacement: i64,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (buffer, length) = request(physical, alternative, spec, width, displacement)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: buffer[..length].to_vec(),
        footprint: footprint(spec.kind, alternative, &[]),
    })
}

fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    spec: BranchSpec,
    width: Width,
    displacement: i64,
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (buffer, length) = request(physical, alternative, spec, width, displacement)?;
    let expected = &buffer[..length];
    let prefix_length = length - if length == 6 { 4 } else { 1 };
    // Distinguish opcode/length errors (`MalformedEncoding`) from displacement mismatches (`EncodedFormMismatch`).
    if bytes.len() != length || bytes[..prefix_length] != expected[..prefix_length] {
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

macro_rules! define_branch_form_pair {
    ($(($encode_fn:ident, $validate_fn:ident, $spec:ident, $width:ident)),+ $(,)?) => {
        $(
            pub fn $encode_fn(
                physical: &ValidatedPhysicalRegisterModel,
                alternative: MachineAlternativeKey,
                displacement: i64,
            ) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
                encode(physical, alternative, $spec, Width::$width, displacement)
            }

            pub fn $validate_fn(
                physical: &ValidatedPhysicalRegisterModel,
                alternative: MachineAlternativeKey,
                displacement: i64,
                bytes: &[u8],
            ) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
                validate(physical, alternative, $spec, Width::$width, displacement, bytes)
            }
        )+
    };
}

define_branch_form_pair! {
    (encode_x86_64_selected_nonzero_branch_form, validate_x86_64_selected_nonzero_branch_form, NONZERO, Near),
    (encode_x86_64_selected_short_nonzero_branch_form, validate_x86_64_selected_short_nonzero_branch_form, NONZERO, Short),
    (encode_x86_64_selected_zero_branch_form, validate_x86_64_selected_zero_branch_form, ZERO, Near),
    (encode_x86_64_selected_short_zero_branch_form, validate_x86_64_selected_short_zero_branch_form, ZERO, Short),
    (encode_x86_64_selected_u64_less_than_branch_form, validate_x86_64_selected_u64_less_than_branch_form, U64_LT, Variant),
    (encode_x86_64_selected_i64_less_than_branch_form, validate_x86_64_selected_i64_less_than_branch_form, I64_LT, Variant),
    (encode_x86_64_selected_u64_greater_or_equal_branch_form, validate_x86_64_selected_u64_greater_or_equal_branch_form, U64_GE, Variant),
    (encode_x86_64_selected_i64_greater_or_equal_branch_form, validate_x86_64_selected_i64_greater_or_equal_branch_form, I64_GE, Variant),
    (encode_x86_64_selected_u64_less_or_equal_branch_form, validate_x86_64_selected_u64_less_or_equal_branch_form, U64_LE, Variant),
    (encode_x86_64_selected_u64_greater_than_branch_form, validate_x86_64_selected_u64_greater_than_branch_form, U64_GT, Variant),
}
