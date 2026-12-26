// Unit tests for frame application, x86-64/AArch64 branch widening, loop-header alignment, and published branch readback in `frame_application`.

use super::{
    FunctionFragment, FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
    FunctionFragmentControlProvenance, FunctionFragmentEmissionPlan,
    FunctionFragmentFrameApplication, FunctionFragmentFrameApplicationError,
    FunctionFragmentInstructionSpan, FunctionFragmentInternalMachineFixup,
    TargetFrameProtocolEncodingPlan,
};
use encoding_admission::frame_protocol::{
    FrameProtocolByteSpan, FunctionTargetFrameProtocolEncoding, TargetFrameProtocolEncodingPolicy,
};
use isa_aarch64::AARCH64_CONDITIONAL_BRANCH_BYTE_REACH;
use machine_code::{
    FunctionFragmentBlockSpan, FunctionFragmentConditionalBranchPredicate,
    FunctionFragmentInternalMachineFixupKind, FunctionFragmentInternalMachineFixupState,
};
use register_model::{PhysicalRegisterModelIdentity, TargetRegisterEnvironmentIdentity};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
    SelectedInstructionProvenance,
};
use semantic_vocabulary::{EdgeId, MachineId, WorkScheduleIdentity};
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

// These fixtures describe the original, unframed code for independent replay.
// Feed the same instruction bytes and row-relative fixups to the production emitter.
fn apply_frame_protocol_to_fragments(
    source: &FunctionFragmentEmissionPlan,
    protocol: &TargetFrameProtocolEncodingPlan,
    physical: &register_model::ValidatedPhysicalRegisterModel,
) -> Result<FunctionFragmentFrameApplication, crate::FunctionTextLayoutError> {
    use machine_code::fragment_origins::{
        FragmentBlockOrigin, FragmentFunctionOrigin, FragmentInstructionOrigin,
    };
    use machine_code::{
        ResolvedSelectedBlockLayout, ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout,
    };
    let mut fragments = source.clone();
    let mut frames = Vec::new();
    for (function, controls) in fragments
        .functions
        .iter_mut()
        .zip(fixture_controls(source, physical))
    {
        let mut origin = FragmentFunctionOrigin {
            machine: function.machine,
            entry_block: function.blocks[0].block,
            attachment: function.attachment,
            provenance: function.provenance.clone(),
            blocks: Vec::new(),
        };
        let mut layout = ResolvedSelectedFunctionLayout {
            machine: function.machine,
            byte_count: function.byte_count,
            blocks: Vec::new(),
        };
        for block in &function.blocks {
            let mut origins = FragmentBlockOrigin {
                id: block.block,
                instructions: Vec::new(),
            };
            let mut rows = ResolvedSelectedBlockLayout {
                block: block.block,
                offset: block.offset,
                byte_count: block.byte_count,
                instructions: Vec::new(),
            };
            for row in &block.instructions {
                assert!(
                    row.image_address_fixup.is_none()
                        && row.normalized_foreign_call_fixup.is_none()
                );
                let fixup = row.internal_machine_fixup.as_ref();
                origins
                    .instructions
                    .push(FragmentInstructionOrigin::from_parts(
                        row.instruction,
                        row.provenance.clone(),
                        Ok(row.control.clone()),
                        fixup.map(|f| f.callee),
                        None,
                        None,
                        Ok(false),
                    ));
                rows.instructions.push(ResolvedSelectedFormRow { instruction: row.instruction, alternative: row.alternative, offset: row.offset,
                    bytes: row.bytes.clone(), branch: row.branch.clone(), image_address_fixup: None, normalized_foreign_call_fixup: None,
                    internal_machine_fixup: fixup.map(|f| std::sync::Arc::new(machine_code::SelectedFormInternalMachineFixup {
                        kind: f.kind, state: machine_code::SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1,
                        callee: f.callee, opcode_row_offset: (f.opcode_function_offset - row.offset).try_into().unwrap(),
                        patch_row_offset: (f.patch_function_offset - row.offset).try_into().unwrap(),
                        reference_row_offset: (f.reference_function_offset - row.offset).try_into().unwrap(),
                        patch_byte_width: f.patch_byte_width, addend: f.addend,
                    })) });
            }
            origin.blocks.push(origins);
            layout.blocks.push(rows);
        }
        let row = super::unique_protocol(protocol, function.machine)?;
        let writer = super::FrameWriter::new(
            function.machine,
            function.byte_count,
            row.prologue.bytes(&protocol.bytes).unwrap(),
            row.epilogue.bytes(&protocol.bytes).unwrap(),
        )?;
        let (mut framed, mut frame) =
            crate::fragment_emission::emit_function(&origin, &layout, writer)?;
        let pgo_profile = crate::pgo_layout::PgoProfile::from_env();
        let resolved_controls = crate::pgo_layout::reorder_function_fragment(
            &mut framed,
            &mut frame.epilogues,
            source.target.architecture,
            &controls,
            &pgo_profile,
        )?;
        super::patch_branches(
            &mut framed,
            &mut frame.epilogues,
            source.target.architecture,
            &resolved_controls,
        )?;
        *function = framed;
        frames.push(frame);
    }
    Ok(FunctionFragmentFrameApplication {
        functions: frames,
        fragments,
    })
}

fn validate_frame_protocol_application(
    source: &FunctionFragmentEmissionPlan,
    protocol: &TargetFrameProtocolEncodingPlan,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    candidate: &FunctionFragmentFrameApplication,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    super::validate_frame_protocol_application(
        source,
        protocol,
        &fixture_controls(source, physical),
        super::FrameProtocolValidationOptions {
            run_pgo_layout: true,
            ..Default::default()
        },
        candidate,
    )
    .map(|_| ())
}

fn fixture_controls(
    source: &FunctionFragmentEmissionPlan,
    physical: &register_model::ValidatedPhysicalRegisterModel,
) -> Vec<machine_code::EncodedControlIndex> {
    use machine_code::{
        BranchDisplacementField as Field, EncodedBranchAlternative, EncodedControlAlternatives,
        SelectedFormDecodedFootprint,
    };
    macro_rules! form {
        ($encoded:expr, $key:expr, $field:expr, $offset:expr, $reference:expr) => {{
            let encoded = $encoded.unwrap();
            let fp = encoded.footprint();
            EncodedBranchAlternative {
                alternative: $key,
                bytes: encoded.bytes().to_vec(),
                field: $field,
                field_offset: $offset,
                reference_offset: $reference,
                footprint: SelectedFormDecodedFootprint {
                    register_reads: fp.register_reads.clone(),
                    register_writes: fp.register_writes.clone(),
                    implicit_defs: fp.encoded.implicit_unit_defs.clone(),
                    implicit_clobbers: fp.encoded.implicit_unit_clobbers.clone(),
                    encoded: fp.encoded.clone(),
                },
            }
        }};
    }
    let rows = source.functions.iter().flat_map(|f| f.instructions()).filter_map(|row| {
        let branch = row.branch.as_deref()?;
        let mut key = row.alternative;
        let forms = match source.target.architecture {
            target::Architecture::X86_64 if matches!(branch, FunctionFragmentBranchEvidence::Jump(_)) => EncodedControlAlternatives {
                baseline: form!(isa_x86_64::encode_x86_64_selected_jump_form(physical, key, 0), key, Field::Relative32, 1, 5),
                widened: None, shortened: None,
            },
            target::Architecture::X86_64 => {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "test fixture encodes only conditional branch MachineAlternativeFamily variants"
                )]
                let encode = |key: MachineAlternativeKey, short| match key.family {
                    MachineAlternativeFamily::ConditionalBranchNonZero if short => isa_x86_64::encode_x86_64_selected_short_nonzero_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchNonZero => isa_x86_64::encode_x86_64_selected_nonzero_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchZero if short => isa_x86_64::encode_x86_64_selected_short_zero_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchZero => isa_x86_64::encode_x86_64_selected_zero_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchU64LessThan => isa_x86_64::encode_x86_64_selected_u64_less_than_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchI64LessThan => isa_x86_64::encode_x86_64_selected_i64_less_than_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual => isa_x86_64::encode_x86_64_selected_u64_greater_or_equal_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual => isa_x86_64::encode_x86_64_selected_i64_greater_or_equal_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchU64LessOrEqual => isa_x86_64::encode_x86_64_selected_u64_less_or_equal_branch_form(physical, key, 0),
                    MachineAlternativeFamily::ConditionalBranchU64GreaterThan => isa_x86_64::encode_x86_64_selected_u64_greater_than_branch_form(physical, key, 0),
                    _ => panic!("fixture requires a conditional branch"),
                };
                if !matches!(key.family, MachineAlternativeFamily::ConditionalBranchNonZero | MachineAlternativeFamily::ConditionalBranchZero) { key.variant = 0; }
                let short = MachineAlternativeKey { variant: u32::from(!matches!(key.family, MachineAlternativeFamily::ConditionalBranchNonZero | MachineAlternativeFamily::ConditionalBranchZero)), ..key };
                EncodedControlAlternatives {
                    baseline: form!(encode(key, false), key, Field::Relative32, 2, 6),
                    shortened: Some(form!(encode(short, true), short, Field::Relative8, 1, 2)), widened: None,
                }
            }
            target::Architecture::Aarch64 if matches!(branch, FunctionFragmentBranchEvidence::Jump(_)) => EncodedControlAlternatives {
                baseline: form!(isa_aarch64::encode_aarch64_selected_jump_form(physical, key, 0), key, Field::Aarch64Branch26, 0, 0),
                widened: None, shortened: None,
            },
            target::Architecture::Aarch64 => {
                let FunctionFragmentBranchEvidence::Conditional(branch) = branch else { unreachable!() };
                if branch.decoded_register_reads.len() == 1 {
                    EncodedControlAlternatives {
                        baseline: form!(isa_aarch64::encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(physical,
                            branch.decoded_register_reads[0], 0), key, Field::Aarch64Conditional19, 0, 0),
                        widened: None, shortened: None,
                    }
                } else {
                    EncodedControlAlternatives {
                        baseline: form!(isa_aarch64::encode_aarch64_selected_conditional_branch_form(physical, key, key.family,
                            isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1, 0), key, Field::Aarch64Conditional19, 0, 0),
                        widened: Some(form!(isa_aarch64::encode_aarch64_selected_conditional_branch_form(physical, key, key.family,
                            isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1, 4), key, Field::Aarch64Branch26, 4, 4)), shortened: None,
                    }
                }
            }
            target::Architecture::Riscv64 | target::Architecture::Alpha | target::Architecture::Wasm32 | target::Architecture::Wasm64 => {
                unreachable!("native-only frame-application test")
            }
        };
        Some(machine_code::SelectedFormEncodingRow {
            instruction: row.instruction, alternative: forms.baseline.alternative,
            machine_disposition: machine_code::SelectedFormMachineDisposition::RetainedV1,
            state: machine_code::SelectedFormEncodingState::DeferredControl {
                reason: machine_code::DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives: std::sync::Arc::new(forms),
            }, address: machine_code::SelectedFormAddressHandle::default(), code: Default::default(), footprint: Default::default(),
        })
    }).collect::<Vec<_>>();
    machine_code::EncodedControlIndex::partition(
        &rows,
        source.functions.iter().map(|function| {
            function
                .instructions()
                .filter(|row| row.branch.is_some())
                .count()
        }),
    )
    .unwrap()
}

fn source_plan() -> FunctionFragmentEmissionPlan {
    let machine = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let call = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(1),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::CallScalar,
            variant: 0,
        },
        offset: 0,
        bytes: (vec![0xe8, 0, 0, 0, 0]).into(),
        branch: None,
        internal_machine_fixup: Some(std::sync::Arc::new(FunctionFragmentInternalMachineFixup {
            kind: FunctionFragmentInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1,
            state: FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1,
            callee,
            opcode_function_offset: 0,
            patch_function_offset: 1,
            reference_function_offset: 5,
            patch_byte_width: 4,
            addend: 0,
        })),
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control: FunctionFragmentControlProvenance::InternalCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            owner: target_vocabulary::CallSiteOwner::Operation(
                semantic_vocabulary::OperationId::new(1).unwrap(),
            ),
        },
    };
    let ret = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(2),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::ReturnScalar,
            variant: 0,
        },
        offset: 5,
        bytes: (vec![0xc3]).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control: FunctionFragmentControlProvenance::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };
    FunctionFragmentEmissionPlan {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([3; 32]),
        },
        work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(
            &selected_instructions::test_support::placeholder_plan(1),
        ),
        target: NativeTarget::linux_x64(),
        entry: machine,
        functions: vec![FunctionFragment {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            byte_count: 6,
            bytes: vec![0xe8, 0, 0, 0, 0, 0xc3],
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(1),
                offset: 0,
                byte_count: 6,
                instructions: vec![call, ret],
            }],
        }],
    }
}

fn protocol(machine: MachineId) -> TargetFrameProtocolEncodingPlan {
    TargetFrameProtocolEncodingPlan {
        frame_layout: crate::test_plans::frame_plan(),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([5; 32]),
        physical_register_model: PhysicalRegisterModelIdentity::from_bytes([6; 32]),
        target: NativeTarget::linux_x64(),
        policy: TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1,
        functions: vec![FunctionTargetFrameProtocolEncoding {
            machine,
            prologue: FrameProtocolByteSpan {
                offset: 0,
                length: 1,
            },
            epilogue: FrameProtocolByteSpan {
                offset: 1,
                length: 1,
            },
            prologue_steps: Default::default(),
            epilogue_steps: Default::default(),
        }],
        bytes: vec![0xaa, 0xbb],
        steps: Vec::new(),
    }
}

fn physical() -> &'static register_model::ValidatedPhysicalRegisterModel {
    isa_x86_64::validated_x86_64_physical_register_model()
}

#[test]
fn frame_bytes_shift_selected_rows_and_internal_call_fixups_exactly() {
    let source = source_plan();
    let machine = source.entry;
    let application =
        apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()).unwrap();
    let function = &application.fragments.functions[0];
    assert_eq!(function.bytes, vec![0xaa, 0xe8, 0, 0, 0, 0, 0xbb, 0xc3]);
    assert_eq!(function.byte_count, 8);
    assert_eq!(function.blocks[0].offset, 1);
    assert_eq!(function.blocks[0].byte_count, 7);
    assert_eq!(function.blocks[0].instructions[0].offset, 1);
    assert_eq!(function.blocks[0].instructions[1].offset, 7);
    let fixup = function.blocks[0].instructions[0]
        .internal_machine_fixup()
        .unwrap();
    assert_eq!(fixup.opcode_function_offset, 1);
    assert_eq!(fixup.patch_function_offset, 2);
    assert_eq!(fixup.reference_function_offset, 6);
    assert_eq!(application.functions[0].prologue_function_offset, 0);
    assert_eq!(application.functions[0].epilogues.len(), 1);
    assert_eq!(application.functions[0].epilogues[0].function_offset, 6);
    assert_eq!(application.functions[0].epilogues[0].byte_count, 1);
}

#[test]
fn crash_keeps_frame_without_return_cleanup_and_rejects_following_instructions() {
    for cause in [
        terminal_psi::CrashCause::Trap,
        terminal_psi::CrashCause::Abort,
    ] {
        let mut source = source_plan();
        let machine = source.entry;
        let row = &mut source.functions[0].blocks[0].instructions[1];
        row.control = FunctionFragmentControlProvenance::Crash {
            psi_edge: EdgeId::new(1).unwrap(),
            cause,
        };
        row.alternative.family = MachineAlternativeFamily::Crash;
        let application =
            apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()).unwrap();
        assert!(application.functions[0].epilogues.is_empty());
        assert_eq!(
            application.fragments.functions[0].bytes.len(),
            source.functions[0].bytes.len() + 1
        );
        validate_frame_protocol_application(&source, &protocol(machine), physical(), &application)
            .unwrap();
        let mut changed = application.clone();
        changed.fragments.functions[0].blocks[0].instructions[1].control =
            FunctionFragmentControlProvenance::Return {
                psi_return_edge: EdgeId::new(1).unwrap(),
            };
        assert!(
            validate_frame_protocol_application(&source, &protocol(machine), physical(), &changed,)
                .is_err()
        );
        source.functions[0].blocks[0].instructions[0].control =
            FunctionFragmentControlProvenance::Crash {
                psi_edge: EdgeId::new(2).unwrap(),
                cause,
            };
        assert!(
            apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()).is_err()
        );
    }
}

#[test]
fn process_exit_keeps_prologue_without_inventing_return_epilogue() {
    let mut source = source_plan();
    let machine = source.entry;
    let row = &mut source.functions[0].blocks[0].instructions[1];
    row.control = FunctionFragmentControlProvenance::HostedExitProcess {
        completion_edge: EdgeId::new(1).unwrap(),
    };
    row.alternative.family = MachineAlternativeFamily::HostedExitProcessI32;
    let application =
        apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()).unwrap();
    assert!(application.functions[0].epilogues.is_empty());
    assert_eq!(
        application.fragments.functions[0].bytes,
        vec![0xaa, 0xe8, 0, 0, 0, 0, 0xc3]
    );
    validate_frame_protocol_application(&source, &protocol(machine), physical(), &application)
        .unwrap();
    let mut changed = application.clone();
    changed.fragments.functions[0].blocks[0].instructions[1].control =
        FunctionFragmentControlProvenance::HostedExitProcess {
            completion_edge: EdgeId::new(2).unwrap(),
        };
    assert!(
        validate_frame_protocol_application(&source, &protocol(machine), physical(), &changed,)
            .is_err()
    );
    source.functions[0].blocks[0].instructions[0].control =
        FunctionFragmentControlProvenance::HostedExitProcess {
            completion_edge: EdgeId::new(2).unwrap(),
        };
    assert!(apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()).is_err());
}

#[test]
fn malformed_block_and_nonfinal_return_shapes_fail_closed() {
    let mut source = source_plan();
    let machine = source.entry;
    let repeated = source.functions[0].blocks[0].clone();
    source.functions[0].blocks.push(repeated);
    assert!(matches!(
        apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()),
        Err(crate::FunctionTextLayoutError::Fragment(
            crate::ResolvedFragmentEmissionError::RootMismatch
        ))
    ));

    let mut source = source_plan();
    let controls = &mut source.functions[0].blocks[0].instructions;
    controls[0].control = FunctionFragmentControlProvenance::Return {
        psi_return_edge: EdgeId::new(2).unwrap(),
    };
    controls[1].control = FunctionFragmentControlProvenance::InternalCall {
        target: selected_instructions::SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
        owner: target_vocabulary::CallSiteOwner::Operation(
            semantic_vocabulary::OperationId::new(1).unwrap(),
        ),
    };
    assert!(
        matches!(apply_frame_protocol_to_fragments(&source, &protocol(machine), physical()),
        Err(crate::FunctionTextLayoutError::Frame(FunctionFragmentFrameApplicationError::MissingFinalReturn(id))) if id == machine)
    );
}

#[test]
fn frame_epilogue_growth_widens_out_of_range_rel8_and_preserves_in_range_rel8() {
    for (predicate, family, short_opcode, near_opcode) in [
        (
            FunctionFragmentConditionalBranchPredicate::NonZeroV1,
            MachineAlternativeFamily::ConditionalBranchNonZero,
            0x75,
            0x85,
        ),
        (
            FunctionFragmentConditionalBranchPredicate::ZeroV1,
            MachineAlternativeFamily::ConditionalBranchZero,
            0x74,
            0x84,
        ),
        (
            FunctionFragmentConditionalBranchPredicate::U64LessThanV1,
            MachineAlternativeFamily::ConditionalBranchU64LessThan,
            0x72,
            0x82,
        ),
        (
            FunctionFragmentConditionalBranchPredicate::I64LessThanV1,
            MachineAlternativeFamily::ConditionalBranchI64LessThan,
            0x7c,
            0x8c,
        ),
        (
            FunctionFragmentConditionalBranchPredicate::U64LessOrEqualV1,
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual,
            0x76,
            0x86,
        ),
        (
            FunctionFragmentConditionalBranchPredicate::U64GreaterThanV1,
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan,
            0x77,
            0x87,
        ),
    ] {
        for (padding, expected_width, semantic) in [
            (126, 6, true),
            (125, 2, true),
            (126, 6, false),
            (125, 2, false),
        ] {
            let mut source = source_plan();
            let physical = physical();
            let alternative = MachineAlternativeKey {
                family,
                variant: u32::from(!matches!(
                    predicate,
                    FunctionFragmentConditionalBranchPredicate::NonZeroV1
                        | FunctionFragmentConditionalBranchPredicate::ZeroV1
                )),
            };
            let encoded = match predicate {
                FunctionFragmentConditionalBranchPredicate::NonZeroV1 => {
                    isa_x86_64::encode_x86_64_selected_short_nonzero_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::ZeroV1 => {
                    isa_x86_64::encode_x86_64_selected_short_zero_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::U64LessThanV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_less_than_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::I64LessThanV1 => {
                    isa_x86_64::encode_x86_64_selected_i64_less_than_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::U64GreaterOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_greater_or_equal_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::I64GreaterOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_i64_greater_or_equal_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::U64LessOrEqualV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_less_or_equal_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::U64GreaterThanV1 => {
                    isa_x86_64::encode_x86_64_selected_u64_greater_than_branch_form(
                        physical,
                        alternative,
                        padding + 1,
                    )
                }
                FunctionFragmentConditionalBranchPredicate::BranchIfNonZeroI64V1
                | FunctionFragmentConditionalBranchPredicate::BranchIfZeroI64V1 => {
                    unreachable!("AArch64-only branch predicate")
                }
            }
            .unwrap();
            let function = &mut source.functions[0];
            let mut call = function.blocks[0].instructions[0].clone();
            call.instruction = SelectedInstructionId(5);
            call.offset = 2;
            let fixup = std::sync::Arc::make_mut(call.internal_machine_fixup.as_mut().unwrap());
            fixup.opcode_function_offset += 2;
            fixup.patch_function_offset += 2;
            fixup.reference_function_offset += 2;
            let mut branch = function.blocks[0].instructions[0].clone();
            branch.alternative = alternative;
            branch.bytes = (encoded.bytes().to_vec()).into();
            branch.internal_machine_fixup = None;
            branch.control = FunctionFragmentControlProvenance::None;
            branch.branch = Some(std::sync::Arc::new(
                FunctionFragmentBranchEvidence::Conditional(
                    FunctionFragmentConditionalBranchEvidence {
                        predicate,
                        source_block: SelectedBlockId(1),
                        when_taken_edge: semantic.then(|| EdgeId::new(2).unwrap()),
                        when_taken_block: SelectedBlockId(3),
                        when_taken_offset: (padding + 3) as u64,
                        when_fallthrough_edge: semantic.then(|| EdgeId::new(3).unwrap()),
                        when_fallthrough_block: SelectedBlockId(2),
                        when_fallthrough_offset: 2,
                        byte_displacement: padding + 1,
                        decoded_register_reads: encoded.footprint().register_reads.clone().into(),
                        decoded_effects: encoded.footprint().encoded.clone().into(),
                    },
                ),
            ));
            let mut filler = branch.clone();
            filler.instruction = SelectedInstructionId(3);
            filler.offset = 7;
            filler.bytes = (vec![0x90; padding as usize - 5]).into();
            filler.branch = None;
            let mut first_return = function.blocks[0].instructions[1].clone();
            first_return.offset = (padding + 2) as u64;
            let mut last_return = first_return.clone();
            last_return.instruction = SelectedInstructionId(4);
            last_return.offset += 1;
            function.blocks = vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 0,
                    byte_count: 2,
                    instructions: vec![branch],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 2,
                    byte_count: (padding + 1) as u64,
                    instructions: vec![call, filler, first_return],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(3),
                    offset: (padding + 3) as u64,
                    byte_count: 1,
                    instructions: vec![last_return],
                },
            ];
            function.bytes = function
                .instructions()
                .flat_map(|row| row.bytes.to_vec())
                .collect();
            function.byte_count = function.bytes.len() as u64;
            let protocol = protocol(source.entry);
            let application =
                apply_frame_protocol_to_fragments(&source, &protocol, physical).unwrap();
            let branch = &application.fragments.functions[0].blocks[0].instructions[0];
            check_published_branch_bytes(
                &application.fragments,
                &super::prepare_branch_origins(&source, &fixture_controls(&source, physical), true)
                    .unwrap(),
                source.entry,
                branch,
            );
            assert_eq!(branch.bytes.len(), expected_width);
            assert_eq!(
                branch.alternative.variant,
                if expected_width == 6 {
                    0
                } else {
                    alternative.variant
                }
            );
            if expected_width == 6 {
                assert_eq!(&branch.bytes[..2], &[0x0f, near_opcode]);
            } else {
                assert_eq!(branch.bytes[0], short_opcode);
            }
            let FunctionFragmentBranchEvidence::Conditional(evidence) =
                branch.branch.as_deref().unwrap()
            else {
                panic!("conditional branch evidence");
            };
            assert_eq!(evidence.when_taken_edge.is_some(), semantic);
            assert_eq!(evidence.when_fallthrough_edge.is_some(), semantic);
            let growth = expected_width as u64 - 2;
            let function = &application.fragments.functions[0];
            let call = &function.blocks[1].instructions[0];
            let fixup = call.internal_machine_fixup().unwrap();
            assert_eq!(call.offset, 3 + growth);
            assert_eq!(fixup.opcode_function_offset, 3 + growth);
            assert_eq!(fixup.patch_function_offset, 4 + growth);
            assert_eq!(fixup.reference_function_offset, 8 + growth);
            assert_eq!(
                application.functions[0].epilogues[0].function_offset,
                padding as u64 + 3 + growth
            );
            assert_eq!(
                application.functions[0].epilogues[1].function_offset,
                padding as u64 + 5 + growth
            );
            assert_eq!(
                branch
                    .branch
                    .as_deref()
                    .unwrap()
                    .as_conditional()
                    .unwrap()
                    .byte_displacement,
                padding + 2
            );
            validate_frame_protocol_application(&source, &protocol, physical, &application)
                .unwrap();
            let mut corrupted = application.clone();
            corrupted.fragments.functions[0].blocks[0].instructions[0].bytes[1] ^= 1;
            corrupted.fragments.functions[0].bytes[2] ^= 1;
            assert!(
                validate_frame_protocol_application(&source, &protocol, physical, &corrupted,)
                    .is_err()
            );
        }
    }
}

struct Aarch64Conditional {
    predicate: FunctionFragmentConditionalBranchPredicate,
    family: MachineAlternativeFamily,
    condition: u32,
    inverse: u32,
}

const AARCH64_CONDITIONALS: [Aarch64Conditional; 3] = [
    Aarch64Conditional {
        predicate: FunctionFragmentConditionalBranchPredicate::NonZeroV1,
        family: MachineAlternativeFamily::ConditionalBranchNonZero,
        condition: 0x1,
        inverse: 0x0,
    },
    Aarch64Conditional {
        predicate: FunctionFragmentConditionalBranchPredicate::U64LessThanV1,
        family: MachineAlternativeFamily::ConditionalBranchU64LessThan,
        condition: 0x3,
        inverse: 0x2,
    },
    Aarch64Conditional {
        predicate: FunctionFragmentConditionalBranchPredicate::I64LessThanV1,
        family: MachineAlternativeFamily::ConditionalBranchI64LessThan,
        condition: 0xb,
        inverse: 0xa,
    },
];

const MEBIBYTE: u64 = 1 << 20;
const AARCH64_RET: u32 = 0xd65f_03c0;
const AARCH64_NOP: u32 = 0xd503_201f;

fn aarch64_row(
    instruction: u32,
    family: MachineAlternativeFamily,
    bytes: Vec<u8>,
    control: FunctionFragmentControlProvenance,
) -> FunctionFragmentInstructionSpan {
    FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(instruction),
        alternative: MachineAlternativeKey { family, variant: 0 },
        offset: 0,
        bytes: bytes.into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control,
    }
}

fn aarch64_source(
    conditional: &Aarch64Conditional,
    branch_width: usize,
    filler: u64,
    backward: bool,
) -> FunctionFragmentEmissionPlan {
    let callee = MachineId::new(2).unwrap();
    let mut call = aarch64_row(
        10,
        MachineAlternativeFamily::CallScalar,
        0x9400_0000_u32.to_le_bytes().to_vec(),
        FunctionFragmentControlProvenance::InternalCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            owner: target_vocabulary::CallSiteOwner::Operation(
                semantic_vocabulary::OperationId::new(1).unwrap(),
            ),
        },
    );
    call.internal_machine_fixup = Some(std::sync::Arc::new(FunctionFragmentInternalMachineFixup {
        kind: FunctionFragmentInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1,
        state: FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1,
        callee,
        opcode_function_offset: 0,
        patch_function_offset: 0,
        reference_function_offset: 0,
        patch_byte_width: 4,
        addend: 0,
    }));
    let branch = aarch64_row(
        1,
        conditional.family,
        vec![0; branch_width],
        FunctionFragmentControlProvenance::None,
    );
    let straight_line = aarch64_row(
        2,
        MachineAlternativeFamily::CopyI64,
        AARCH64_NOP.to_le_bytes().repeat(filler as usize / 4),
        FunctionFragmentControlProvenance::None,
    );
    let returns = [(3, 1), (4, 4)].map(|(instruction, edge)| {
        aarch64_row(
            instruction,
            MachineAlternativeFamily::ReturnScalar,
            AARCH64_RET.to_le_bytes().to_vec(),
            FunctionFragmentControlProvenance::Return {
                psi_return_edge: EdgeId::new(edge).unwrap(),
            },
        )
    });
    let [first_return, last_return] = returns;
    let (rosters, branch_block, taken, fallthrough) = if backward {
        (
            [
                vec![straight_line, first_return],
                vec![branch],
                vec![call, last_return],
            ],
            2,
            1,
            3,
        )
    } else {
        (
            [
                vec![branch],
                vec![call, straight_line, first_return],
                vec![last_return],
            ],
            1,
            3,
            2,
        )
    };

    let mut source = source_plan();
    source.target = NativeTarget::macos_arm64();
    let function = &mut source.functions[0];
    let mut offset = 0_u64;
    function.blocks = rosters
        .into_iter()
        .zip(1..)
        .map(|(mut rows, block)| {
            let start = offset;
            for row in &mut rows {
                row.offset = offset;
                if let Some(fixup) = row
                    .internal_machine_fixup
                    .as_mut()
                    .map(std::sync::Arc::make_mut)
                {
                    fixup.opcode_function_offset = offset;
                    fixup.patch_function_offset = offset;
                    fixup.reference_function_offset = offset;
                }
                offset += row.bytes.len() as u64;
            }
            FunctionFragmentBlockSpan {
                block: SelectedBlockId(block),
                offset: start,
                byte_count: offset - start,
                instructions: rows,
            }
        })
        .collect();
    let block_offset = |blocks: &[FunctionFragmentBlockSpan], block: u32| {
        blocks
            .iter()
            .find(|candidate| candidate.block == SelectedBlockId(block))
            .unwrap()
            .offset
    };
    let taken_offset = block_offset(&function.blocks, taken);
    let fallthrough_offset = block_offset(&function.blocks, fallthrough);
    let row = &mut function.blocks[branch_block as usize - 1].instructions[0];
    let displacement = taken_offset as i64 - row.offset as i64;
    let form = if branch_width == 4 {
        isa_aarch64::Aarch64ConditionalBranchForm::CanonicalWordV1
    } else {
        isa_aarch64::Aarch64ConditionalBranchForm::WidenedPairV1
    };
    let alternative = MachineAlternativeKey {
        family: conditional.family,
        variant: 0,
    };
    let encoded = isa_aarch64::encode_aarch64_selected_conditional_branch_form(
        isa_aarch64::validated_aarch64_physical_register_model(),
        alternative,
        conditional.family,
        form,
        displacement,
    )
    .unwrap();
    row.bytes = (encoded.bytes().to_vec()).into();
    row.branch = Some(std::sync::Arc::new(
        FunctionFragmentBranchEvidence::Conditional(FunctionFragmentConditionalBranchEvidence {
            predicate: conditional.predicate,
            source_block: SelectedBlockId(branch_block),
            when_taken_edge: EdgeId::new(2),
            when_taken_block: SelectedBlockId(taken),
            when_taken_offset: taken_offset,
            when_fallthrough_edge: EdgeId::new(3),
            when_fallthrough_block: SelectedBlockId(fallthrough),
            when_fallthrough_offset: fallthrough_offset,
            byte_displacement: displacement,
            decoded_register_reads: encoded.footprint().register_reads.clone().into(),
            decoded_effects: encoded.footprint().encoded.clone().into(),
        }),
    ));
    function.bytes = function
        .instructions()
        .flat_map(|row| row.bytes.to_vec())
        .collect();
    function.byte_count = function.bytes.len() as u64;
    source
}

fn aarch64_protocol(machine: MachineId) -> TargetFrameProtocolEncodingPlan {
    let mut protocol = protocol(machine);
    protocol.target = NativeTarget::macos_arm64();
    protocol.functions[0].prologue = FrameProtocolByteSpan {
        offset: 0,
        length: 4,
    };
    protocol.functions[0].epilogue = FrameProtocolByteSpan {
        offset: 4,
        length: 4,
    };
    protocol.bytes = [0xa9bf_7bfd_u32, 0xa8c1_7bfd]
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    protocol
}

fn word_at(bytes: &[u8], offset: u64) -> u32 {
    let start = offset as usize;
    u32::from_le_bytes(bytes[start..start + 4].try_into().unwrap())
}

fn decode_conditional(word: u32) -> (u32, i64) {
    assert_eq!(
        word & 0xff00_0010,
        0x5400_0000,
        "{word:#010x} is not B.cond"
    );
    let words = ((((word >> 5) & 0x7ffff) << 13) as i32) >> 13;
    (word & 0xf, i64::from(words) * 4)
}

fn decode_unconditional(word: u32) -> i64 {
    assert_eq!(word & 0xfc00_0000, 0x1400_0000, "{word:#010x} is not B");
    i64::from((((word & 0x03ff_ffff) << 6) as i32) >> 6) * 4
}

fn apply_and_decode_aarch64_branch(
    source: &FunctionFragmentEmissionPlan,
    conditional: &Aarch64Conditional,
    backward: bool,
) -> (usize, FunctionFragmentFrameApplication) {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let protocol = aarch64_protocol(source.entry);
    let application = apply_frame_protocol_to_fragments(source, &protocol, physical).unwrap();
    let function = &application.fragments.functions[0];
    let (branch_block, taken_block, fallthrough_block) =
        if backward { (1, 0, 2) } else { (0, 2, 1) };
    let branch = &function.blocks[branch_block].instructions[0];
    let taken = function.blocks[taken_block].offset;
    let fallthrough = function.blocks[fallthrough_block].offset;
    let evidence = branch.branch.as_deref().unwrap().as_conditional().unwrap();
    assert_eq!(evidence.when_taken_offset, taken);
    assert_eq!(evidence.when_fallthrough_offset, fallthrough);
    assert_eq!(
        evidence.byte_displacement,
        taken as i64 - branch.offset as i64
    );
    assert_eq!(branch.offset + branch.bytes.len() as u64, fallthrough);
    assert_eq!(
        &function.bytes[branch.offset as usize..fallthrough as usize],
        &branch.bytes[..]
    );
    let first = word_at(&function.bytes, branch.offset);
    match branch.bytes.len() {
        4 => {
            assert!(AARCH64_CONDITIONAL_BRANCH_BYTE_REACH.contains(&evidence.byte_displacement));
            assert_eq!(
                decode_conditional(first),
                (conditional.condition, taken as i64 - branch.offset as i64)
            );
        }
        8 => {
            assert!(!AARCH64_CONDITIONAL_BRANCH_BYTE_REACH.contains(&evidence.byte_displacement));
            assert_eq!(decode_conditional(first), (conditional.inverse, 8));
            let far = word_at(&function.bytes, branch.offset + 4);
            assert_eq!(
                branch.offset as i64 + 4 + decode_unconditional(far),
                taken as i64
            );
        }
        width => panic!("unexpected AArch64 conditional width {width}"),
    }
    validate_frame_protocol_application(source, &protocol, physical, &application).unwrap();
    let width = application.fragments.functions[0].blocks[branch_block].instructions[0]
        .bytes
        .len();
    (width, application)
}

#[test]
fn aarch64_frame_growth_widens_conditionals_leaving_imm19_and_keeps_reachable_ones() {
    let cases = [
        (false, MEBIBYTE - 16, 8),
        (false, MEBIBYTE - 20, 4),
        (true, MEBIBYTE - 4, 8),
        (true, MEBIBYTE - 8, 4),
    ];
    for conditional in &AARCH64_CONDITIONALS {
        for (backward, filler, expected_width) in cases {
            let source = aarch64_source(conditional, 4, filler, backward);
            let (width, application) =
                apply_and_decode_aarch64_branch(&source, conditional, backward);
            let predicate = conditional.predicate;
            assert_eq!(width, expected_width, "{predicate:?} backward={backward}");
            let growth = width as u64 - 4;
            let function = &application.fragments.functions[0];
            let epilogues = &application.functions[0].epilogues;
            let (call, expected_call, expected_epilogues) = if backward {
                (
                    &function.blocks[2].instructions[0],
                    16 + filler + growth,
                    [4 + filler, 20 + filler + growth],
                )
            } else {
                (
                    &function.blocks[1].instructions[0],
                    4 + 4 + growth,
                    [8 + filler + 4 + growth, 16 + filler + 4 + growth],
                )
            };
            assert_eq!(call.offset, expected_call);
            let fixup = call.internal_machine_fixup().unwrap();
            assert_eq!(fixup.opcode_function_offset, expected_call);
            assert_eq!(fixup.patch_function_offset, expected_call);
            assert_eq!(fixup.reference_function_offset, expected_call);
            assert_eq!(
                epilogues
                    .iter()
                    .map(|epilogue| epilogue.function_offset)
                    .collect::<Vec<_>>(),
                expected_epilogues
            );
            assert_eq!(function.byte_count, 28 + filler + growth);
            assert_eq!(function.bytes.len() as u64, function.byte_count);
        }
    }
}

#[test]
fn aarch64_layout_widened_conditional_reencodes_its_far_displacement_through_frame_application() {
    for conditional in &AARCH64_CONDITIONALS {
        for backward in [false, true] {
            let source = aarch64_source(conditional, 8, MEBIBYTE, backward);
            let (width, _) = apply_and_decode_aarch64_branch(&source, conditional, backward);
            let predicate = conditional.predicate;
            assert_eq!(width, 8, "{predicate:?} backward={backward}");
        }
    }
}
fn check_published_branch_bytes(
    fragments: &FunctionFragmentEmissionPlan,
    origins: &[crate::relative_branches::FunctionFrameBranchOrigins],
    machine: MachineId,
    original: &FunctionFragmentInstructionSpan,
) {
    let published = |bytes: &[u8]| {
        crate::relative_branches::validate_published_relative_branches(
            fragments, origins, machine, bytes,
        )
    };
    let mut bytes = fragments.function(machine).unwrap().bytes.clone();
    let checked = published(&bytes).unwrap();
    assert!(checked.contains(original.instruction));
    assert!(!checked.contains(SelectedInstructionId(u32::MAX)));
    assert!(published(&bytes[..bytes.len() - 1]).is_err());
    let body_length = bytes.len();
    if fragments.target.architecture == target::Architecture::X86_64 {
        let padding = body_length.next_multiple_of(16) - body_length;
        crate::text_placement::append_x86_64_nop_padding(&mut bytes, padding);
    }
    checked.verify_bytes(&bytes).unwrap();
    assert!(checked.verify_bytes(&bytes[..bytes.len() - 1]).is_err());
    bytes.push(0x90);
    assert!(checked.verify_bytes(&bytes).is_err());
    bytes.pop();
    for index in body_length..bytes.len() {
        bytes[index] ^= 1;
        assert!(checked.verify_bytes(&bytes).is_err());
        bytes[index] ^= 1;
    }
    let offset = usize::try_from(original.offset).unwrap();
    for index in offset..offset + original.bytes.len() {
        for bit in 0..8 {
            bytes[index] ^= 1 << bit;
            assert!(
                published(&bytes[..body_length]).is_err() && checked.verify_bytes(&bytes).is_err(),
                "published byte {index}, bit {bit}"
            );
            bytes[index] ^= 1 << bit;
        }
    }
}

#[test]
fn placed_cbnz_preserves_the_encoded_register_and_backward_target() {
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let register = physical.model().view_named("x5").unwrap().id;
    let mut source = aarch64_source(&AARCH64_CONDITIONALS[0], 4, 32, true);
    let function = &mut source.functions[0];
    let row = &mut function.blocks[1].instructions[0];
    let Some(FunctionFragmentBranchEvidence::Conditional(branch)) =
        row.branch.as_mut().map(std::sync::Arc::make_mut)
    else {
        panic!("expected conditional");
    };
    let cbnz = isa_aarch64::encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
        physical,
        register,
        branch.byte_displacement,
    )
    .unwrap();
    row.bytes.copy_from_slice(cbnz.bytes());
    branch.decoded_register_reads = cbnz.footprint().register_reads.clone().into();
    branch.decoded_effects = cbnz.footprint().encoded.clone().into();
    let offset = row.offset as usize;
    function.bytes[offset..offset + 4].copy_from_slice(cbnz.bytes());
    let controls = fixture_controls(&source, physical);
    let application =
        apply_frame_protocol_to_fragments(&source, &aarch64_protocol(source.entry), physical)
            .unwrap();
    let origins = super::prepare_branch_origins(&source, &controls, true).unwrap();
    let function = application.fragments.function(source.entry).unwrap();
    let placed = &function.blocks[1].instructions[0];
    let displacement =
        i64::try_from(function.blocks[0].offset).unwrap() - i64::try_from(placed.offset).unwrap();
    isa_aarch64::validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
        physical,
        register,
        displacement,
        &placed.bytes,
    )
    .unwrap();
    check_published_branch_bytes(&application.fragments, &origins, source.entry, placed);
}

#[test]
fn current_branch_readback_refuses_changed_targets_bytes_and_rosters() {
    let source = aarch64_source(&AARCH64_CONDITIONALS[0], 4, 32, false);
    let (_, application) =
        apply_and_decode_aarch64_branch(&source, &AARCH64_CONDITIONALS[0], false);
    let physical = isa_aarch64::validated_aarch64_physical_register_model();
    let origins =
        super::prepare_branch_origins(&source, &fixture_controls(&source, physical), true).unwrap();
    let fragments = &application.fragments;
    let original = fragments.functions[0]
        .instructions()
        .find(|row| row.branch.is_some())
        .unwrap();
    // Place the candidate row and its bytes into a copy of the framed
    // function, then read the published branches back from those bytes.
    let check = |origins: &[crate::relative_branches::FunctionFrameBranchOrigins],
                 candidate: &FunctionFragmentInstructionSpan| {
        let mut placed = fragments.clone();
        let function = placed
            .functions
            .iter_mut()
            .find(|function| function.machine == source.entry)
            .unwrap();
        let row = function
            .blocks
            .iter_mut()
            .flat_map(|block| block.instructions.iter_mut())
            .find(|row| row.instruction == candidate.instruction)
            .unwrap();
        *row = candidate.clone();
        let offset = usize::try_from(candidate.offset).unwrap();
        function.bytes[offset..offset + candidate.bytes.len()].copy_from_slice(&candidate.bytes);
        let bytes = function.bytes.clone();
        crate::relative_branches::validate_published_relative_branches(
            &placed,
            origins,
            source.entry,
            &bytes,
        )
    };
    assert!(check(&origins, original).is_ok());
    check_published_branch_bytes(fragments, &origins, source.entry, original);
    let mut changed = original.clone();
    changed.bytes[0] ^= 0x20;
    assert!(check(&origins, &changed).is_err());
    let mut changed = original.clone();
    let FunctionFragmentBranchEvidence::Conditional(branch) = changed
        .branch
        .as_mut()
        .map(std::sync::Arc::make_mut)
        .unwrap()
    else {
        panic!("conditional fixture")
    };
    branch.when_taken_block = branch.when_fallthrough_block;
    assert!(check(&origins, &changed).is_err());
    let mut missing = origins.clone();
    missing[0].branches.clear();
    assert!(check(&missing, original).is_err());
    let mut repeated = origins.clone();
    repeated[0].branches.push(origins[0].branches[0].clone());
    assert!(check(&repeated, original).is_err());
    let mut wrong_origin = origins.clone();
    let FunctionFragmentBranchEvidence::Conditional(branch) =
        &mut wrong_origin[0].branches[0].branch
    else {
        panic!("conditional fixture")
    };
    branch.when_taken_edge = branch.when_fallthrough_edge;
    assert!(check(&wrong_origin, original).is_err());
}

#[test]
fn an_elided_jump_falls_into_the_next_blocks_return_epilogue() {
    let mut source = source_plan();
    let function = &mut source.functions[0];
    let first = SelectedBlockId(1);
    let next = SelectedBlockId(2);
    let mut ret = function.blocks[0].instructions.pop().unwrap();
    ret.offset = 0;
    let row = &mut function.blocks[0].instructions[0];
    row.alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::Jump,
        variant: 0,
    };
    let encoding =
        isa_x86_64::encode_x86_64_selected_jump_form(physical(), row.alternative, 0).unwrap();
    row.control = FunctionFragmentControlProvenance::Jump {
        successor: std::sync::Arc::new(machine_code::FunctionFragmentSuccessorProvenance {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(2).unwrap()),
            block: next,
            source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
            bindings: vec![],
            work: vec![],
        }),
    };
    row.branch = Some(std::sync::Arc::new(FunctionFragmentBranchEvidence::Jump(
        machine_code::ResolvedJumpEvidence {
            source_block: first,
            target_edge: Some(EdgeId::new(2).unwrap()),
            target_block: next,
            target_offset: 0,
            byte_displacement: 0,
            decoded_effects: encoding.footprint().encoded.clone().into(),
        },
    )));
    row.internal_machine_fixup = None;
    row.bytes.clear();
    function.blocks[0].byte_count = 0;
    function.byte_count = 1;
    function.bytes = ret.bytes.to_vec();
    function.blocks.push(FunctionFragmentBlockSpan {
        block: next,
        offset: 0,
        byte_count: 1,
        instructions: vec![ret],
    });
    let machine = function.machine;
    let protocol = protocol(machine);
    let placed = apply_frame_protocol_to_fragments(&source, &protocol, physical()).unwrap();
    validate_frame_protocol_application(&source, &protocol, physical(), &placed).unwrap();
    let fragment = &placed.fragments.functions[0];
    let row = &fragment.blocks[0].instructions[0];
    assert_eq!(row.offset, fragment.blocks[1].offset);
    assert_eq!(row.offset, placed.functions[0].epilogues[0].function_offset);
    assert!(row.bytes.is_empty());
    let controls = fixture_controls(&source, physical());
    let resolved_controls = crate::pgo_layout::ResolvedControls::unchanged(&controls[0]);
    let origins = [super::branch_origins(
        &source.functions[0],
        &resolved_controls,
    )];
    check_published_branch_bytes(&placed.fragments, &origins, machine, row);
    let mut forged = placed.clone();
    forged.fragments.functions[0].blocks[1].offset += 1;
    assert!(validate_frame_protocol_application(&source, &protocol, physical(), &forged).is_err());
}

#[test]
fn x86_64_loop_header_after_elided_jump_preserves_branch_targets() {
    check_loop_entry(true);
}

#[test]
fn x86_64_loop_header_after_encoded_jump_stays_aligned() {
    check_loop_entry(false);
}

fn check_loop_entry(elide_jump: bool) {
    let mut source = source_plan();
    let function = &mut source.functions[0];
    let b1 = SelectedBlockId(1);
    let b2 = SelectedBlockId(2);
    let b3 = SelectedBlockId(3);

    let mut ret = function.blocks[0].instructions.pop().unwrap();
    let mut entry_row = function.blocks[0].instructions.pop().unwrap();
    entry_row.internal_machine_fixup = None;
    entry_row.control = FunctionFragmentControlProvenance::None;
    entry_row.alternative = MachineAlternativeKey {
        family: MachineAlternativeFamily::CopyI64,
        variant: 0,
    };
    entry_row.bytes = vec![0x48, 0x89, 0xc1].into(); // `mov %rax, %rcx` (3 bytes)
    entry_row.offset = 0;

    let jump_alt = MachineAlternativeKey {
        family: MachineAlternativeFamily::Jump,
        variant: 0,
    };
    // A jump to the adjacent header would itself be elided before layout.
    // Jump across the six-byte loop to exercise a real encoded predecessor.
    let jump_target = if elide_jump { b2 } else { b3 };
    let displacement = if elide_jump { 0 } else { 6 };
    let jump_enc =
        isa_x86_64::encode_x86_64_selected_jump_form(physical(), jump_alt, displacement).unwrap();
    let jump_bytes = if elide_jump {
        Vec::new()
    } else {
        jump_enc.bytes().to_vec()
    };
    let header_offset = 3 + jump_bytes.len() as u64;
    let entry_jump = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(20),
        alternative: jump_alt,
        offset: 3,
        bytes: (jump_bytes).into(),
        branch: Some(std::sync::Arc::new(FunctionFragmentBranchEvidence::Jump(
            machine_code::ResolvedJumpEvidence {
                source_block: b1,
                target_edge: Some(EdgeId::new(2).unwrap()),
                target_block: jump_target,
                target_offset: header_offset + displacement as u64,
                byte_displacement: displacement,
                decoded_effects: jump_enc.footprint().encoded.clone().into(),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control: FunctionFragmentControlProvenance::Jump {
            successor: std::sync::Arc::new(machine_code::FunctionFragmentSuccessorProvenance {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(2).unwrap()),
                block: jump_target,
                source_target: semantic_vocabulary::BlockId::new(u64::from(jump_target.0)).unwrap(),
                bindings: vec![],
                work: vec![],
            }),
        },
    };

    // B2 (loop header): `sub $1, %rcx` (4 bytes) + `jne B2` (2-byte short rel8, falls through to B3).
    let loop_body = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(21),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::CopyI64,
            variant: 0,
        },
        offset: header_offset,
        bytes: (vec![0x48, 0x83, 0xe9, 0x01]).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control: FunctionFragmentControlProvenance::None,
    };
    let cond_alt = MachineAlternativeKey {
        family: MachineAlternativeFamily::ConditionalBranchNonZero,
        variant: 0,
    };
    let cond_enc =
        isa_x86_64::encode_x86_64_selected_short_nonzero_branch_form(physical(), cond_alt, -6)
            .unwrap();
    let back_branch = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(22),
        alternative: cond_alt,
        offset: header_offset + 4,
        bytes: (cond_enc.bytes().to_vec()).into(),
        branch: Some(std::sync::Arc::new(
            FunctionFragmentBranchEvidence::Conditional(
                FunctionFragmentConditionalBranchEvidence {
                    predicate: machine_code::FunctionFragmentConditionalBranchPredicate::NonZeroV1,
                    source_block: b2,
                    when_taken_edge: Some(EdgeId::new(3).unwrap()),
                    when_taken_block: b2,
                    when_taken_offset: header_offset,
                    when_fallthrough_edge: Some(EdgeId::new(4).unwrap()),
                    when_fallthrough_block: b3,
                    when_fallthrough_offset: header_offset + 6,
                    byte_displacement: -6,
                    decoded_effects: cond_enc.footprint().encoded.clone().into(),
                    decoded_register_reads: cond_enc.footprint().register_reads.clone().into(),
                },
            ),
        )),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: SelectedInstructionProvenance::default(),
        control: FunctionFragmentControlProvenance::None,
    };

    ret.offset = header_offset + 6;
    let mut all_bytes = Vec::new();
    all_bytes.extend_from_slice(&entry_row.bytes);
    all_bytes.extend_from_slice(&entry_jump.bytes);
    all_bytes.extend_from_slice(&loop_body.bytes);
    all_bytes.extend_from_slice(&back_branch.bytes);
    all_bytes.extend_from_slice(&ret.bytes);

    function.bytes = all_bytes;
    function.byte_count = function.bytes.len() as u64;
    function.blocks = vec![
        FunctionFragmentBlockSpan {
            block: b1,
            offset: 0,
            byte_count: header_offset,
            instructions: vec![entry_row, entry_jump],
        },
        FunctionFragmentBlockSpan {
            block: b2,
            offset: header_offset,
            byte_count: 6,
            instructions: vec![loop_body, back_branch],
        },
        FunctionFragmentBlockSpan {
            block: b3,
            offset: header_offset + 6,
            byte_count: ret.bytes.len() as u64,
            instructions: vec![ret],
        },
    ];

    let machine = function.machine;
    let protocol = protocol(machine);
    let placed = apply_frame_protocol_to_fragments(&source, &protocol, physical()).unwrap();
    validate_frame_protocol_application(&source, &protocol, physical(), &placed).unwrap();

    let fragment = &placed.fragments.functions[0];
    let b1_end = fragment.blocks[0].offset + fragment.blocks[0].byte_count;
    let b2_off = fragment.blocks[1].offset;
    let b2_end = b2_off + fragment.blocks[1].byte_count;
    let b3_off = fragment.blocks[2].offset;

    assert_eq!(
        fragment.blocks[0].instructions[1].bytes.is_empty(),
        elide_jump
    );
    let pad_len = (b2_off - b1_end) as usize;
    if elide_jump && cfg!(feature = "compact-loop-entry") {
        assert_eq!(pad_len, 0);
        assert_ne!(b2_off % 16, 0);
    } else {
        assert_eq!(b2_off % 16, 0);
        assert!(pad_len > 0 && pad_len < 16);
    }
    let mut expected_pad = Vec::new();
    crate::text_placement::append_x86_64_nop_padding(&mut expected_pad, pad_len);
    assert_eq!(
        &fragment.bytes[b1_end as usize..b2_off as usize],
        expected_pad.as_slice()
    );

    // Forward-only exit block B3 is NOT padded.
    assert_eq!(b3_off, b2_end);

    // Backward branch targets B2 with exact PC-relative displacement.
    let back_row = &fragment.blocks[1].instructions[1];
    let Some(FunctionFragmentBranchEvidence::Conditional(cond)) = back_row.branch.as_deref() else {
        panic!("expected conditional back-edge");
    };
    assert_eq!(cond.when_taken_offset, b2_off);
    assert_eq!(cond.when_fallthrough_offset, b3_off);
    assert_eq!(
        cond.byte_displacement,
        -(fragment.blocks[1].byte_count as i64)
    );

    // Reject a modified padding byte or, without padding, a modified loop body.
    let mut tampered = placed.clone();
    tampered.fragments.functions[0].bytes[b1_end as usize] ^= 0xff;
    assert!(
        validate_frame_protocol_application(&source, &protocol, physical(), &tampered).is_err()
    );
}

#[test]
fn validate_frame_protocol_handles_borrowed_source_and_protocol_ordering_paths() {
    let mut plan = source_plan();
    let m1 = plan.functions[0].machine;
    let m2 = MachineId::new(m1.get() + 1).unwrap();
    let mut second = plan.functions[0].clone();
    second.machine = m2;
    plan.functions.push(second);

    let mut prot = protocol(m1);
    let mut second_prot = prot.functions[0];
    second_prot.machine = m2;
    prot.functions.push(second_prot);

    let placed = apply_frame_protocol_to_fragments(&plan, &prot, physical()).unwrap();
    let controls = fixture_controls(&plan, physical());

    // Aligned sorted protocol with run_pgo_layout = false exercises FragmentRef::Borrowed and ProtocolLookup::Aligned.
    super::validate_frame_protocol_application(
        &plan,
        &prot,
        &controls,
        super::FrameProtocolValidationOptions::default(),
        &placed,
    )
    .unwrap();

    // Unsorted protocol rows exercise ProtocolLookup::Sorted fallback.
    let mut reversed_prot = prot.clone();
    reversed_prot.functions.reverse();
    super::validate_frame_protocol_application(
        &plan,
        &reversed_prot,
        &controls,
        super::FrameProtocolValidationOptions::default(),
        &placed,
    )
    .unwrap();

    // Sorted but non-aligned (duplicate) protocol rows must reject with FunctionRosterMismatch.
    let mut dup_prot = prot;
    dup_prot.functions[1].machine = m1;
    assert_eq!(
        super::validate_frame_protocol_application(
            &plan,
            &dup_prot,
            &controls,
            super::FrameProtocolValidationOptions::default(),
            &placed,
        ),
        Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch)
    );
}
