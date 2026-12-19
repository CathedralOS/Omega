// Support module independently decoding carried deferred branch/jump alternatives (`baseline`, AArch64 `widened`, x86_64 `shortened`) against ISA decoders without regenerating bytes.

use crate::OptimizedSelectedFormEncodingError as Error;
use machine_code::{BranchDisplacementField as Field, EncodedControlAlternatives};
use post_allocation_machine::PostAllocationMachineInstruction;
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{MachineAlternativeFamily as Family, SelectedInstructionKind as Kind};
use target::{Architecture, NativeTarget};

macro_rules! matches_alternative {
    ($row:expr, $encoded:expr, $key:expr, $field:expr, $offset:expr, $reference:expr) => {{
        let row = $row;
        let encoded = $encoded;
        let footprint = encoded.footprint();
        row.alternative == $key
            && row.bytes.as_slice() == encoded.bytes()
            && row.field == $field
            && row.field_offset == $offset
            && row.reference_offset == $reference
            && row.footprint.register_reads == footprint.register_reads
            && row.footprint.register_writes == footprint.register_writes
            && row.footprint.implicit_defs == footprint.encoded.implicit_unit_defs
            && row.footprint.implicit_clobbers == footprint.encoded.implicit_unit_clobbers
            && row.footprint.encoded == footprint.encoded
    }};
}

/// Decode the supplied forms independently; do not regenerate their bytes.
pub(crate) fn validate(
    target: NativeTarget,
    kind: Kind,
    machine: &PostAllocationMachineInstruction,
    physical: &ValidatedPhysicalRegisterModel,
    forms: &EncodedControlAlternatives,
) -> Result<(), Error> {
    let jump = kind == Kind::Jump;
    if forms.widened.is_some() != (target.architecture == Architecture::Aarch64 && !jump)
        || forms.shortened.is_some() != (target.architecture == Architecture::X86_64 && !jump)
    {
        return Err(Error::ArtifactMismatch);
    }
    for (form, row) in std::iter::once((0, &forms.baseline))
        .chain(forms.widened.iter().map(|row| (1, row)))
        .chain(forms.shortened.iter().map(|row| (2, row)))
    {
        let mut key = machine.alternative.key;
        // x86_64 rel8 short forms for comparison branches use alternative variant 1; zero/nonzero
        // branches use dedicated short validators with their original variant.
        if form == 2
            && !matches!(
                kind,
                Kind::ConditionalBranchNonZero | Kind::ConditionalBranchZero
            )
        {
            key.variant = 1;
        }
        let matched = match target.architecture {
            Architecture::X86_64 => {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
                let decoded = match kind {
                    Kind::Jump => {
                        isa_x86_64::validate_x86_64_selected_jump_form(physical, key, 0, &row.bytes)
                    }
                    Kind::ConditionalBranchNonZero if form == 2 => {
                        isa_x86_64::validate_x86_64_selected_short_nonzero_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchNonZero => {
                        isa_x86_64::validate_x86_64_selected_nonzero_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchZero if form == 2 => {
                        isa_x86_64::validate_x86_64_selected_short_zero_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchZero => {
                        isa_x86_64::validate_x86_64_selected_zero_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchU64LessThan => {
                        isa_x86_64::validate_x86_64_selected_u64_less_than_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchI64LessThan => {
                        isa_x86_64::validate_x86_64_selected_i64_less_than_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchU64GreaterOrEqual => {
                        isa_x86_64::validate_x86_64_selected_u64_greater_or_equal_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchI64GreaterOrEqual => {
                        isa_x86_64::validate_x86_64_selected_i64_greater_or_equal_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchU64LessOrEqual => {
                        isa_x86_64::validate_x86_64_selected_u64_less_or_equal_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    Kind::ConditionalBranchU64GreaterThan => {
                        isa_x86_64::validate_x86_64_selected_u64_greater_than_branch_form(
                            physical, key, 0, &row.bytes,
                        )
                    }
                    _ => return Err(Error::ArtifactMismatch),
                }
                .map_err(Error::X86_64)?;
                if form == 2 {
                    matches_alternative!(row, decoded, key, Field::Relative8, 1, 2)
                } else {
                    matches_alternative!(
                        row,
                        decoded,
                        key,
                        Field::Relative32,
                        if jump { 1 } else { 2 },
                        if jump { 5 } else { 6 }
                    )
                }
            }
            Architecture::Aarch64 => {
                if jump {
                    matches_alternative!(
                        row,
                        isa_aarch64::validate_aarch64_selected_jump_form(
                            physical, key, 0, &row.bytes
                        )
                        .map_err(Error::Aarch64)?,
                        key,
                        Field::Aarch64Branch26,
                        0,
                        0
                    )
                } else {
                    #[allow(clippy::wildcard_enum_match_arm)]
                    // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
                    let decoded = match kind {
                        Kind::BranchIfNonZeroI64 | Kind::BranchIfZeroI64 => {
                            let [source] = &*machine.operands else {
                                return Err(Error::ArtifactMismatch);
                            };
                            let family = if kind == Kind::BranchIfZeroI64 {
                                Family::BranchIfZeroI64
                            } else {
                                Family::BranchIfNonZeroI64
                            };
                            isa_aarch64::validate_aarch64_selected_branch_if_zero_form(
                                physical,
                                key,
                                family,
                                if form == 1 {
                                    isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1
                                } else {
                                    isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1
                                },
                                source.view,
                                if form == 1 { 4 } else { 0 },
                                &row.bytes,
                            )
                            .map_err(Error::Aarch64)?
                        }
                        _ => {
                            #[allow(clippy::wildcard_enum_match_arm)]
                            // Subset dispatch over 595+ variant SelectedInstructionKind catalog.
                            let family = match kind {
                                Kind::ConditionalBranchNonZero => Family::ConditionalBranchNonZero,
                                Kind::ConditionalBranchZero => Family::ConditionalBranchZero,
                                Kind::ConditionalBranchU64LessThan => {
                                    Family::ConditionalBranchU64LessThan
                                }
                                Kind::ConditionalBranchI64LessThan => {
                                    Family::ConditionalBranchI64LessThan
                                }
                                Kind::ConditionalBranchU64GreaterOrEqual => {
                                    Family::ConditionalBranchU64GreaterOrEqual
                                }
                                Kind::ConditionalBranchI64GreaterOrEqual => {
                                    Family::ConditionalBranchI64GreaterOrEqual
                                }
                                Kind::ConditionalBranchU64LessOrEqual => {
                                    Family::ConditionalBranchU64LessOrEqual
                                }
                                Kind::ConditionalBranchU64GreaterThan => {
                                    Family::ConditionalBranchU64GreaterThan
                                }
                                _ => return Err(Error::ArtifactMismatch),
                            };
                            isa_aarch64::validate_aarch64_selected_conditional_branch_form(
                                physical,
                                key,
                                family,
                                if form == 1 {
                                    isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1
                                } else {
                                    isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1
                                },
                                if form == 1 { 4 } else { 0 },
                                &row.bytes,
                            )
                            .map_err(Error::Aarch64)?
                        }
                    };
                    if form == 1 {
                        matches_alternative!(row, decoded, key, Field::Aarch64Branch26, 4, 4)
                    } else {
                        matches_alternative!(row, decoded, key, Field::Aarch64Conditional19, 0, 0)
                    }
                }
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::ArtifactMismatch);
            }
        };
        if !matched || row.footprint.encoded != machine.alternative.encoded {
            return Err(Error::ArtifactMismatch);
        }
    }
    Ok(())
}
