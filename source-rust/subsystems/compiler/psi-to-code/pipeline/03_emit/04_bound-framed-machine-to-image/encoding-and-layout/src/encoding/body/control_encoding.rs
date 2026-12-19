// We pre-encode every legal branch template (`baseline`, `shortened`, or
// `widened`) with a zeroed displacement field so layout can patch offsets
// without re-invoking the ISA encoders.

use encoding_admission::OptimizedSelectedFormEncodingError as Error;
use machine_code::{
    BranchDisplacementField as Field, EncodedBranchAlternative, EncodedControlAlternatives,
    SelectedFormDecodedFootprint,
};
use post_allocation_machine::PostAllocationMachineInstruction;
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, SelectedInstructionKind as Kind,
};
use target::{Architecture, NativeTarget};

macro_rules! alternative {
    ($encoded:expr, $expected:expr, $key:expr, $field:expr, $offset:expr, $reference:expr) => {{
        let encoded = $encoded;
        let footprint = encoded.footprint();
        if footprint.encoded != *$expected {
            return Err(Error::ArtifactMismatch);
        }
        EncodedBranchAlternative {
            alternative: $key,
            bytes: encoded.bytes().to_vec(),
            field: $field,
            field_offset: $offset,
            reference_offset: $reference,
            footprint: SelectedFormDecodedFootprint {
                register_reads: footprint.register_reads.clone(),
                register_writes: footprint.register_writes.clone(),
                implicit_defs: footprint.encoded.implicit_unit_defs.clone(),
                implicit_clobbers: footprint.encoded.implicit_unit_clobbers.clone(),
                encoded: footprint.encoded.clone(),
            },
        }
    }};
}

pub(crate) fn encode(
    target: NativeTarget,
    kind: Kind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<EncodedControlAlternatives, Error> {
    let key = machine.alternative.key;
    let expected = &machine.alternative.encoded;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    let family = match kind {
        Kind::Jump => Family::Jump,
        Kind::ConditionalBranchNonZero => Family::ConditionalBranchNonZero,
        Kind::ConditionalBranchZero => Family::ConditionalBranchZero,
        Kind::BranchIfNonZeroI64 => Family::BranchIfNonZeroI64,
        Kind::BranchIfZeroI64 => Family::BranchIfZeroI64,
        Kind::ConditionalBranchU64LessThan => Family::ConditionalBranchU64LessThan,
        Kind::ConditionalBranchI64LessThan => Family::ConditionalBranchI64LessThan,
        Kind::ConditionalBranchU64GreaterOrEqual => Family::ConditionalBranchU64GreaterOrEqual,
        Kind::ConditionalBranchI64GreaterOrEqual => Family::ConditionalBranchI64GreaterOrEqual,
        Kind::ConditionalBranchU64LessOrEqual => Family::ConditionalBranchU64LessOrEqual,
        Kind::ConditionalBranchU64GreaterThan => Family::ConditionalBranchU64GreaterThan,
        _ => return Err(Error::ArtifactMismatch),
    };
    if key.family != family {
        return Err(Error::ArtifactMismatch);
    }
    let result = match target.architecture {
        Architecture::X86_64 => {
            if matches!(kind, Kind::BranchIfNonZeroI64 | Kind::BranchIfZeroI64) {
                return Err(Error::ArtifactMismatch);
            }
            let encode = |key: MachineAlternativeKey, short: bool| {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                match kind {
                    Kind::Jump => isa_x86_64::encode_x86_64_selected_jump_form(physical, key, 0),
                    Kind::ConditionalBranchNonZero if short => {
                        isa_x86_64::encode_x86_64_selected_short_nonzero_branch_form(
                            physical, key, 0,
                        )
                    }
                    Kind::ConditionalBranchNonZero => {
                        isa_x86_64::encode_x86_64_selected_nonzero_branch_form(physical, key, 0)
                    }
                    Kind::ConditionalBranchZero if short => {
                        isa_x86_64::encode_x86_64_selected_short_zero_branch_form(physical, key, 0)
                    }
                    Kind::ConditionalBranchZero => {
                        isa_x86_64::encode_x86_64_selected_zero_branch_form(physical, key, 0)
                    }
                    Kind::ConditionalBranchU64LessThan => {
                        isa_x86_64::encode_x86_64_selected_u64_less_than_branch_form(
                            physical, key, 0,
                        )
                    }
                    Kind::ConditionalBranchI64LessThan => {
                        isa_x86_64::encode_x86_64_selected_i64_less_than_branch_form(
                            physical, key, 0,
                        )
                    }
                    Kind::ConditionalBranchU64GreaterOrEqual => {
                        isa_x86_64::encode_x86_64_selected_u64_greater_or_equal_branch_form(
                            physical, key, 0,
                        )
                    }
                    Kind::ConditionalBranchI64GreaterOrEqual => {
                        isa_x86_64::encode_x86_64_selected_i64_greater_or_equal_branch_form(
                            physical, key, 0,
                        )
                    }
                    Kind::ConditionalBranchU64LessOrEqual => {
                        isa_x86_64::encode_x86_64_selected_u64_less_or_equal_branch_form(
                            physical, key, 0,
                        )
                    }
                    Kind::ConditionalBranchU64GreaterThan => {
                        isa_x86_64::encode_x86_64_selected_u64_greater_than_branch_form(
                            physical, key, 0,
                        )
                    }
                    _ => unreachable!("the control family was checked"),
                }
                .map_err(Error::X86_64)
            };
            let jump = kind == Kind::Jump;
            let baseline_encoded = encode(key, false)?;
            let shortened_encoded = if jump {
                None
            } else {
                let short_key = MachineAlternativeKey {
                    variant: if matches!(
                        kind,
                        Kind::ConditionalBranchNonZero | Kind::ConditionalBranchZero
                    ) {
                        key.variant
                    } else {
                        1
                    },
                    ..key
                };
                Some((short_key, encode(short_key, true)?))
            };
            let baseline = alternative!(
                baseline_encoded,
                expected,
                key,
                Field::Relative32,
                if jump { 1 } else { 2 },
                if jump { 5 } else { 6 }
            );
            let shortened = match shortened_encoded {
                Some((short_key, encoded)) => Some(alternative!(
                    encoded,
                    expected,
                    short_key,
                    Field::Relative8,
                    1,
                    2
                )),
                None => None,
            };
            EncodedControlAlternatives {
                baseline,
                widened: None,
                shortened,
            }
        }
        Architecture::Aarch64 => {
            if kind == Kind::Jump {
                let baseline_encoded =
                    isa_aarch64::encode_aarch64_selected_jump_form(physical, key, 0)
                        .map_err(Error::Aarch64)?;
                EncodedControlAlternatives {
                    baseline: alternative!(
                        baseline_encoded,
                        expected,
                        key,
                        Field::Aarch64Branch26,
                        0,
                        0
                    ),
                    widened: None,
                    shortened: None,
                }
            } else if matches!(kind, Kind::BranchIfNonZeroI64 | Kind::BranchIfZeroI64) {
                let [source] = &*machine.operands else {
                    return Err(Error::ArtifactMismatch);
                };
                let baseline = isa_aarch64::encode_aarch64_selected_branch_if_zero_form(
                    physical,
                    key,
                    family,
                    isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1,
                    source.view,
                    0,
                )
                .map_err(Error::Aarch64)?;
                // In the widened two-word pair (inverted conditional + `b imm26`),
                // the second word branches relative to its own PC at offset +4.
                let widened = isa_aarch64::encode_aarch64_selected_branch_if_zero_form(
                    physical,
                    key,
                    family,
                    isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1,
                    source.view,
                    4,
                )
                .map_err(Error::Aarch64)?;
                EncodedControlAlternatives {
                    baseline: alternative!(
                        baseline,
                        expected,
                        key,
                        Field::Aarch64Conditional19,
                        0,
                        0
                    ),
                    widened: Some(alternative!(
                        widened,
                        expected,
                        key,
                        Field::Aarch64Branch26,
                        4,
                        4
                    )),
                    shortened: None,
                }
            } else {
                let baseline = isa_aarch64::encode_aarch64_selected_conditional_branch_form(
                    physical,
                    key,
                    family,
                    isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1,
                    0,
                )
                .map_err(Error::Aarch64)?;
                // The second instruction branches relative to itself, four
                // bytes after the source conditional. Its template field is zero.
                let widened = isa_aarch64::encode_aarch64_selected_conditional_branch_form(
                    physical,
                    key,
                    family,
                    isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1,
                    4,
                )
                .map_err(Error::Aarch64)?;
                EncodedControlAlternatives {
                    baseline: alternative!(
                        baseline,
                        expected,
                        key,
                        Field::Aarch64Conditional19,
                        0,
                        0
                    ),
                    widened: Some(alternative!(
                        widened,
                        expected,
                        key,
                        Field::Aarch64Branch26,
                        4,
                        4
                    )),
                    shortened: None,
                }
            }
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            return Err(Error::ArtifactMismatch);
        }
    };
    Ok(result)
}
