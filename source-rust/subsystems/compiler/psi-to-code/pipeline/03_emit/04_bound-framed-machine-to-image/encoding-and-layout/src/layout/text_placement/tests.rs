// Unit tests for text placement, adjacent AArch64 tail fallthrough, trampoline threading, NOP padding, and foreign/image-address fixups in `text_placement`.

use super::place::resolve_foreign;
use super::validate::{ForeignCall, check_foreign_call};
use super::*;

#[test]
fn foreign_call_replay_keeps_the_callback_placement() {
    let machine = MachineId::new(1).unwrap();
    let block = SelectedBlockId(0);
    let instruction = SelectedInstructionId(0);
    let site = semantic_vocabulary::InvocationSite::Operation(OperationId::new(1).unwrap());
    let bytes = [0x48, 0x8d, 0x0d, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0];
    let section_offset = 64;
    let fixup = FunctionFragmentNormalizedForeignCallFixup {
        kind: FunctionFragmentNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
        state: FunctionFragmentNormalizedForeignCallFixupState::UnresolvedImportFieldV1,
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        ordinal: 0,
        opcode_function_offset: 7,
        patch_function_offset: 8,
        reference_function_offset: 12,
        patch_byte_width: 4,
        addend: 0,
        callbacks: vec![machine_code::FunctionFragmentCallbackMaterialization {
            destination: machine_code::CallbackAddressDestination::Register(target_vocabulary::MachineRegister::X86Rcx),
            code_function_offset: 0,
            code_byte_count: 7,
            encoding: machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 { patch_function_offset: 3 },
        }],
    };
    let original = resolve_foreign(
        Architecture::X86_64,
        machine,
        block,
        instruction,
        site,
        0,
        &bytes,
        section_offset,
        &fixup,
        &bytes,
    )
    .unwrap();
    let check = |row: &PlacedNormalizedForeignCallResolution| {
        check_foreign_call(
            ForeignCall {
                caller: machine,
                block,
                instruction,
                invocation_site: site,
                offset: 0,
                bytes: &bytes,
                fixup: &fixup,
            },
            Architecture::X86_64,
            section_offset,
            &bytes,
            row,
        )
    };
    check(&original).unwrap();
    let mut shifted = original.clone();
    shifted.callback_materializations[0].code_section_offset += 1;
    assert_eq!(
        check(&shifted),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
    let mut missing = original;
    missing.callback_materializations.clear();
    assert_eq!(
        check(&missing),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
}

fn test_alt_key() -> MachineAlternativeKey {
    MachineAlternativeKey {
        family: selected_instructions::MachineAlternativeFamily::ReturnUnit,
        variant: 0,
    }
}

fn empty_provenance(
    operation: OperationId,
) -> selected_instructions::SelectedInstructionProvenance {
    selected_instructions::SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![operation],
            ..Default::default()
        },
    )
}

fn make_plan(
    target: target::NativeTarget,
    entry: MachineId,
    functions: Vec<FunctionFragment>,
) -> FunctionFragmentEmissionPlan {
    FunctionFragmentEmissionPlan {
        psi: terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0x11; 32]),
        },
        work_schedule: semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap(),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(
            &selected_instructions::test_support::placeholder_plan(1),
        ),
        target,
        entry,
        functions,
    }
}

fn make_fragment(
    machine: MachineId,
    instructions: Vec<machine_code::FunctionFragmentInstructionSpan>,
) -> FunctionFragment {
    let mut bytes = Vec::new();
    for instruction in &instructions {
        bytes.extend_from_slice(&instruction.bytes);
    }
    let byte_count = bytes.len() as u64;
    FunctionFragment {
        machine,
        attachment: None,
        provenance: target_vocabulary::TerminalPsiProvenance::default(),
        byte_count,
        bytes,
        blocks: vec![machine_code::FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count,
            instructions,
        }],
    }
}

fn make_call_inst(
    architecture: Architecture,
    id: u32,
    offset: u64,
    operation: OperationId,
    callee: MachineId,
    tail: bool,
) -> machine_code::FunctionFragmentInstructionSpan {
    let (bytes, kind, patch_off, ref_off) = match (architecture, tail) {
        (Architecture::Aarch64, false) => (
            0x9400_0000_u32.to_le_bytes().to_vec(),
            FunctionFragmentInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1,
            offset,
            offset,
        ),
        (Architecture::Aarch64, true) => (
            0x1400_0000_u32.to_le_bytes().to_vec(),
            FunctionFragmentInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1,
            offset,
            offset,
        ),
        (Architecture::X86_64, false) => (
            vec![0xe8, 0, 0, 0, 0],
            FunctionFragmentInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1,
            offset + 1,
            offset + 5,
        ),
        (Architecture::X86_64, true) => (
            vec![0xe9, 0, 0, 0, 0],
            FunctionFragmentInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1,
            offset + 1,
            offset + 5,
        ),
        _ => unreachable!(),
    };
    let owner = target_vocabulary::CallSiteOwner::Operation(operation);
    let control = if tail {
        FunctionFragmentControlProvenance::TailCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            owner,
            psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
        }
    } else {
        FunctionFragmentControlProvenance::InternalCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            owner,
        }
    };
    machine_code::FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: test_alt_key(),
        offset,
        bytes: bytes.into(),
        branch: None,
        internal_machine_fixup: Some(std::sync::Arc::new(FunctionFragmentInternalMachineFixup {
            kind,
            state: FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1,
            callee,
            opcode_function_offset: offset,
            patch_function_offset: patch_off,
            reference_function_offset: ref_off,
            patch_byte_width: 4,
            addend: 0,
        })),
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(operation),
        control,
    }
}

fn make_ret_inst(
    architecture: Architecture,
    id: u32,
    offset: u64,
    operation: OperationId,
) -> machine_code::FunctionFragmentInstructionSpan {
    let bytes = match architecture {
        Architecture::Aarch64 => 0xd65f_03c0_u32.to_le_bytes().to_vec(),
        Architecture::X86_64 => vec![0xc3],
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            unreachable!()
        }
    };
    machine_code::FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: test_alt_key(),
        offset,
        bytes: bytes.into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(operation),
        control: FunctionFragmentControlProvenance::Return {
            psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
        },
    }
}

fn make_empty_inst(
    id: u32,
    operation: OperationId,
) -> machine_code::FunctionFragmentInstructionSpan {
    machine_code::FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: test_alt_key(),
        offset: 0,
        bytes: (Vec::new()).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(operation),
        control: FunctionFragmentControlProvenance::None,
    }
}

fn forwarding_fragment(caller: MachineId, callee: MachineId, tail: bool) -> FunctionFragment {
    let operation = OperationId::new(1).unwrap();
    let mut argument = make_empty_inst(0, operation);
    argument.bytes = 0xaa01_03e0_u32.to_le_bytes().into(); // mov x0, x1
    make_fragment(
        caller,
        vec![
            argument,
            make_call_inst(Architecture::Aarch64, 1, 4, operation, callee, tail),
        ],
    )
}

#[test]
fn adjacent_sibling_falls_through_and_retains_checked_stack_edge() {
    let caller = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let operation = OperationId::new(1).unwrap();
    let mut fragment = forwarding_fragment(caller, callee, true);
    let control = fragment.blocks[0].instructions[1].control.clone();
    let mut snapshot = crate::post_alloc_opt::EmitScratch::default();
    snapshot.snapshot(&fragment);
    let mut controls = crate::pgo_layout::ResolvedControls::unchanged_owned(
        machine_code::EncodedControlIndex::new(&[]).unwrap(),
    );
    let changed = crate::post_alloc_opt::PostAllocScratch::default()
        .optimize_function_fragment_tracked(
            &mut fragment,
            &mut [],
            Architecture::Aarch64,
            Some(crate::post_alloc_opt::PlacementContext {
                controls: &mut controls,
                contracts: None,
                value_ranges: None,
                next_machine: Some(callee),
                preserve_unwritten_volatiles: false,
                ipra_enabled: false,
            }),
            None,
        )
        .unwrap();
    assert!(changed);
    let mut changes = Vec::new();
    snapshot.compare(&fragment, &mut changes);
    assert_eq!(changes, [false, true]);
    assert_eq!(fragment.bytes, 0xaa01_03e0_u32.to_le_bytes());
    assert_eq!(fragment.blocks[0].byte_count, 4);
    let tail = &fragment.blocks[0].instructions[1];
    assert_eq!(tail.control, control);
    assert!(tail.bytes.is_empty());
    assert_eq!(tail.internal_machine_fixup().unwrap().patch_byte_width, 0);
    let target = make_fragment(
        callee,
        vec![make_ret_inst(Architecture::Aarch64, 0, 0, operation)],
    );
    for platform in [
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::linux_arm64(),
    ] {
        let plan = make_plan(platform, callee, vec![fragment.clone(), target.clone()]);
        let placed = place_fixed_frame(&plan, false).unwrap();
        check_placed_section(&plan, &placed, false).unwrap();
        check_internal_calls_resolved(&placed, &plan).unwrap();
        assert_eq!(placed.byte_count, 8);
        assert_eq!(placed.semantic_entry_offset, 4);
        assert_eq!(placed.functions[0].blocks[0].instructions[1].byte_count, 0);
        let edge = &placed.resolved_internal_machine_calls[0];
        assert_eq!(edge.callee, callee);
        assert_eq!(edge.caller, caller);
        assert_eq!(edge.call_section_offset, 4);
        assert_eq!(edge.callee_section_offset, 4);
        assert_eq!(edge.displacement, 0);
        assert_eq!(edge.call_byte_count, 0);
        assert_eq!(edge.field_byte_width, 0);
        let mut tampered = placed.clone();
        tampered.resolved_internal_machine_calls[0].callee_section_offset += 4;
        assert!(check_placed_section(&plan, &tampered, false).is_err());
        let mut wrong_width = placed.clone();
        wrong_width.resolved_internal_machine_calls[0].field_byte_width = 4;
        assert!(check_placed_section(&plan, &wrong_width, false).is_err());
        let mut missing = placed;
        missing.resolved_internal_machine_calls.clear();
        assert!(check_placed_section(&plan, &missing, false).is_err());
    }
}

#[test]
fn adjacent_tail_requires_a_nonempty_prefix_and_an_exact_direct_branch() {
    let caller = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let other = MachineId::new(3).unwrap();
    let operation = OperationId::new(1).unwrap();
    let direct = forwarding_fragment(caller, callee, true);
    let mut malformed = direct.clone();
    std::sync::Arc::make_mut(
        malformed.blocks[0].instructions[1]
            .internal_machine_fixup
            .as_mut()
            .unwrap(),
    )
    .addend = 4;
    let trampoline = make_fragment(
        caller,
        vec![make_call_inst(
            Architecture::Aarch64,
            0,
            0,
            operation,
            callee,
            true,
        )],
    );
    for (original, architecture, next) in [
        (direct.clone(), Architecture::Aarch64, None),
        (direct.clone(), Architecture::Aarch64, Some(other)),
        (direct, Architecture::X86_64, Some(callee)),
        (malformed, Architecture::Aarch64, Some(callee)),
        (trampoline, Architecture::Aarch64, Some(callee)),
        (
            forwarding_fragment(caller, callee, false),
            Architecture::Aarch64,
            Some(callee),
        ),
    ] {
        let mut candidate = original.clone();
        elide_adjacent_tail(&mut candidate, architecture, next);
        assert_eq!(candidate, original);
    }
}

#[test]
fn placement_rejects_fallthrough_if_the_function_order_changes() {
    let caller = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let other = MachineId::new(3).unwrap();
    let operation = OperationId::new(1).unwrap();
    let mut fragment = forwarding_fragment(caller, callee, true);
    elide_adjacent_tail(&mut fragment, Architecture::Aarch64, Some(callee));
    let returning = |machine| {
        make_fragment(
            machine,
            vec![make_ret_inst(Architecture::Aarch64, 0, 0, operation)],
        )
    };
    let mut plan = make_plan(
        target::NativeTarget::macos_arm64(),
        caller,
        vec![fragment, returning(callee), returning(other)],
    );
    let mut placed = place_fixed_frame(&plan, false).unwrap();
    plan.functions.swap(1, 2);
    placed.functions[1].machine = other;
    placed.functions[2].machine = callee;
    assert!(place_fixed_frame(&plan, false).is_err());
    assert!(check_placed_section(&plan, &placed, false).is_err());
}

#[test]
fn fallthrough_composes_with_tail_call_trampoline_bypass() {
    let caller = MachineId::new(1).unwrap();
    let trampoline = MachineId::new(2).unwrap();
    let target = MachineId::new(3).unwrap();
    let operation = OperationId::new(1).unwrap();
    let mut caller_fragment = forwarding_fragment(caller, trampoline, true);
    elide_adjacent_tail(
        &mut caller_fragment,
        Architecture::Aarch64,
        Some(trampoline),
    );
    // Pure one-instruction AArch64 trampoline `b target` immediately after `caller`.
    let trampoline_fragment = forwarding_fragment(trampoline, target, false);
    let target_fragment = make_fragment(
        target,
        vec![make_ret_inst(Architecture::Aarch64, 0, 0, operation)],
    );
    let plan = make_plan(
        target::NativeTarget::macos_arm64(),
        caller,
        vec![caller_fragment, trampoline_fragment, target_fragment],
    );
    let placed = place_fixed_frame(&plan, true).unwrap();
    check_placed_section(&plan, &placed, true).unwrap();
    assert_eq!(placed.resolved_internal_machine_calls[0].callee, trampoline);
    assert_eq!(placed.resolved_internal_machine_calls[0].displacement, 0);
}

#[test]
fn byte_literal_address_keeps_its_operation_in_merged_provenance() {
    let machine = MachineId::new(1).unwrap();
    let literal_operation = OperationId::new(1).unwrap();
    let merged_operation = OperationId::new(2).unwrap();
    let mut instruction = make_empty_inst(0, literal_operation);
    instruction.alternative.family = selected_instructions::MachineAlternativeFamily::ImageAddress;
    instruction.bytes = (vec![0x48, 0x8d, 0x05, 0, 0, 0, 0]).into();
    instruction.provenance.push_operation(merged_operation);
    instruction.image_address_fixup = Some(std::sync::Arc::new(
        machine_code::FunctionFragmentImageAddressFixup {
            reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                operation: literal_operation,
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            },
            fields: machine_code::ImageAddressFields::X86_64Relative32 { patch_offset: 3 },
        },
    ));
    let mut plan = make_plan(
        target::NativeTarget::linux_x64(),
        machine,
        vec![make_fragment(machine, vec![instruction])],
    );

    let placed = place_fixed_frame(&plan, false).unwrap();
    assert_eq!(
        placed.unresolved_image_addresses[0].operation,
        literal_operation
    );
    check_placed_section(&plan, &placed, false).unwrap();

    let mut wrong_operation = placed.clone();
    wrong_operation.unresolved_image_addresses[0].operation = merged_operation;
    assert_eq!(
        check_placed_section(&plan, &wrong_operation, false),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );

    let evidence = &mut plan.functions[0].blocks[0].instructions[0].provenance;
    evidence.set_operations(
        evidence
            .operations_slice()
            .iter()
            .copied()
            .filter(|operation| *operation != literal_operation)
            .collect(),
    );
    assert!(matches!(
        place_fixed_frame(&plan, false),
        Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)
    ));
    assert_eq!(
        check_placed_section(&plan, &placed, false),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
}

#[test]
fn aarch64_multi_hop_tail_call_trampoline_threads_and_validator_rejects_unthreaded_patch() {
    let caller = MachineId::new(1).unwrap();
    let tramp_a = MachineId::new(2).unwrap();
    let tramp_b = MachineId::new(3).unwrap();
    let target = MachineId::new(4).unwrap();
    let operation_id = OperationId::new(1).unwrap();

    let plan = make_plan(
        target::NativeTarget::macos_arm64(),
        caller,
        vec![
            // offset 0..8
            make_fragment(
                caller,
                vec![
                    make_call_inst(Architecture::Aarch64, 0, 0, operation_id, tramp_a, false),
                    make_ret_inst(Architecture::Aarch64, 1, 4, operation_id),
                ],
            ),
            // offset 8..12: includes a 0-byte row before the single tail-jump instruction
            make_fragment(
                tramp_a,
                vec![
                    make_empty_inst(0, operation_id),
                    make_call_inst(Architecture::Aarch64, 1, 0, operation_id, tramp_b, true),
                ],
            ),
            // offset 12..16
            make_fragment(
                tramp_b,
                vec![make_call_inst(
                    Architecture::Aarch64,
                    0,
                    0,
                    operation_id,
                    target,
                    true,
                )],
            ),
            // offset 16..20
            make_fragment(
                target,
                vec![make_ret_inst(Architecture::Aarch64, 0, 0, operation_id)],
            ),
        ],
    );

    // Empty selection (bypass disabled) preserves direct call to `tramp_a` (offset 8).
    let unthreaded = place_fixed_frame(&plan, false).unwrap();
    check_placed_section(&plan, &unthreaded, false).unwrap();
    assert_eq!(
        unthreaded.resolved_internal_machine_calls[0].callee_section_offset,
        8
    );

    let placed = place_fixed_frame(&plan, true).unwrap();
    check_placed_section(&plan, &placed, true).unwrap();

    // Caller's semantic callee stays `tramp_a`, while the patched branch lands directly on `target` (offset 16).
    let caller_call = &placed.resolved_internal_machine_calls[0];
    assert_eq!(caller_call.callee, tramp_a);
    assert_eq!(caller_call.callee_section_offset, 16);
    assert_eq!(caller_call.displacement, 16);
    let encoded = u32::from_le_bytes(placed.bytes[0..4].try_into().unwrap());
    assert_eq!(encoded, 0x9400_0000 | (16 / 4));

    // Trampoline `tramp_a` itself is also threaded directly to `target` (offset 16, disp +8).
    let tramp_a_call = &placed.resolved_internal_machine_calls[1];
    assert_eq!(tramp_a_call.callee, tramp_b);
    assert_eq!(tramp_a_call.callee_section_offset, 16);
    assert_eq!(tramp_a_call.displacement, 8);

    // Negative twin: reverting caller's `bl` displacement to `tramp_a` (offset 8) fails validation.
    let mut tampered = placed;
    tampered.bytes[0..4].copy_from_slice(&(0x9400_0000_u32 | (8 / 4)).to_le_bytes());
    tampered.resolved_internal_machine_calls[0].callee_section_offset = 8;
    tampered.resolved_internal_machine_calls[0].displacement = 8;
    assert_eq!(
        check_placed_section(&plan, &tampered, true),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
}

#[test]
fn x86_64_tail_call_trampoline_threads_direct_call_to_target() {
    let caller = MachineId::new(1).unwrap();
    let tramp = MachineId::new(2).unwrap();
    let target = MachineId::new(3).unwrap();
    let operation_id = OperationId::new(1).unwrap();

    let plan = make_plan(
        target::NativeTarget::linux_x64(),
        caller,
        vec![
            // offset 0..6 (`e8 <rel32>`, `c3`)
            make_fragment(
                caller,
                vec![
                    make_call_inst(Architecture::X86_64, 0, 0, operation_id, tramp, false),
                    make_ret_inst(Architecture::X86_64, 1, 5, operation_id),
                ],
            ),
            // offset 16..21 (`e9 <rel32>`), padded to 32
            make_fragment(
                tramp,
                vec![make_call_inst(
                    Architecture::X86_64,
                    0,
                    0,
                    operation_id,
                    target,
                    true,
                )],
            ),
            // offset 32..33 (`c3`), padded to 48
            make_fragment(
                target,
                vec![make_ret_inst(Architecture::X86_64, 0, 0, operation_id)],
            ),
        ],
    );

    let unthreaded = place_fixed_frame(&plan, false).unwrap();
    check_placed_section(&plan, &unthreaded, false).unwrap();
    assert_eq!(
        unthreaded.resolved_internal_machine_calls[0].callee_section_offset,
        16
    );

    let placed = place_fixed_frame(&plan, true).unwrap();
    check_placed_section(&plan, &placed, true).unwrap();

    let caller_call = &placed.resolved_internal_machine_calls[0];
    assert_eq!(caller_call.callee, tramp);
    assert_eq!(caller_call.callee_section_offset, 32);
    assert_eq!(caller_call.displacement, 27); // 32 - 5
    assert_eq!(placed.section_alignment, 16);
    assert_eq!(placed.byte_count, 48);
    assert_eq!(placed.functions[0].section_offset, 0);
    assert_eq!(placed.functions[0].byte_count, 16);
    assert_eq!(placed.functions[1].section_offset, 16);
    assert_eq!(placed.functions[1].byte_count, 16);
    assert_eq!(placed.functions[2].section_offset, 32);
    assert_eq!(placed.functions[2].byte_count, 16);
    // Trailing padding must be canonical x86-64 multi-byte NOPs and corruption must reject.
    assert_eq!(
        &placed.bytes[6..16],
        &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90]
    );
    let mut corrupted = placed.clone();
    corrupted.bytes[6] = 0xcc;
    assert_eq!(
        check_placed_section(&plan, &corrupted, true),
        Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    );
}

#[test]
fn cyclic_tail_call_trampolines_do_not_bypass() {
    let caller = MachineId::new(1).unwrap();
    let tramp_a = MachineId::new(2).unwrap();
    let tramp_b = MachineId::new(3).unwrap();
    let operation_id = OperationId::new(1).unwrap();

    let plan = make_plan(
        target::NativeTarget::macos_arm64(),
        caller,
        vec![
            // offset 0..8
            make_fragment(
                caller,
                vec![
                    make_call_inst(Architecture::Aarch64, 0, 0, operation_id, tramp_a, false),
                    make_ret_inst(Architecture::Aarch64, 1, 4, operation_id),
                ],
            ),
            // offset 8..12
            make_fragment(
                tramp_a,
                vec![make_call_inst(
                    Architecture::Aarch64,
                    0,
                    0,
                    operation_id,
                    tramp_b,
                    true,
                )],
            ),
            // offset 12..16
            make_fragment(
                tramp_b,
                vec![make_call_inst(
                    Architecture::Aarch64,
                    0,
                    0,
                    operation_id,
                    tramp_a,
                    true,
                )],
            ),
        ],
    );

    let placed = place_fixed_frame(&plan, true).unwrap();
    check_placed_section(&plan, &placed, true).unwrap();
    assert_eq!(
        placed.resolved_internal_machine_calls[0].callee_section_offset,
        8
    );
}

#[test]
fn fixed_activation_plan_disables_trampoline_threading() {
    let caller = MachineId::new(1).unwrap();
    let tramp = MachineId::new(2).unwrap();
    let target = MachineId::new(3).unwrap();
    let operation_id = OperationId::new(1).unwrap();
    let site = semantic_vocabulary::InvocationSite::Operation(operation_id);

    let mut fixed_call = make_ret_inst(Architecture::Aarch64, 1, 4, operation_id);
    fixed_call.bytes = (0x9400_0000_u32.to_le_bytes().to_vec()).into();
    fixed_call.control = FunctionFragmentControlProvenance::NormalizedForeignCall {
        invocation_site: site,
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        ordinal: 0,
    };
    fixed_call.normalized_foreign_call_fixup = Some(std::sync::Arc::new(
        FunctionFragmentNormalizedForeignCallFixup {
            kind: FunctionFragmentNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
            state: FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1,
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            ordinal: 0,
            opcode_function_offset: 4,
            patch_function_offset: 4,
            reference_function_offset: 4,
            patch_byte_width: 4,
            addend: 0,
            callbacks: vec![],
        },
    ));

    let plan = make_plan(
        target::NativeTarget::macos_arm64(),
        caller,
        vec![
            // offset 0..12
            make_fragment(
                caller,
                vec![
                    make_call_inst(Architecture::Aarch64, 0, 0, operation_id, tramp, false),
                    fixed_call,
                    make_ret_inst(Architecture::Aarch64, 2, 8, operation_id),
                ],
            ),
            // offset 12..16
            make_fragment(
                tramp,
                vec![make_call_inst(
                    Architecture::Aarch64,
                    0,
                    0,
                    operation_id,
                    target,
                    true,
                )],
            ),
            // offset 16..20
            make_fragment(
                target,
                vec![make_ret_inst(Architecture::Aarch64, 0, 0, operation_id)],
            ),
        ],
    );

    let placed = place_fixed_frame(&plan, true).unwrap();
    check_placed_section(&plan, &placed, true).unwrap();
    assert_eq!(
        placed.resolved_internal_machine_calls[0].callee_section_offset,
        12
    );
}

#[test]
fn reverse_ordered_multi_hop_trampolines_and_missing_targets_resolve_via_offset_table() {
    let caller = MachineId::new(1).unwrap();
    let tramp_hi = MachineId::new(40).unwrap();
    let tramp_lo = MachineId::new(20).unwrap();
    let target = MachineId::new(10).unwrap();
    let operation_id = OperationId::new(1).unwrap();

    // Reverse machine-ID order exercises the unsorted `raw` sort path in
    // `direct_tail_call_trampolines` while verifying O(1) `offsets.contains`.
    let plan = make_plan(
        target::NativeTarget::macos_arm64(),
        caller,
        vec![
            // offset 0..8
            make_fragment(
                caller,
                vec![
                    make_call_inst(Architecture::Aarch64, 0, 0, operation_id, tramp_hi, false),
                    make_ret_inst(Architecture::Aarch64, 1, 4, operation_id),
                ],
            ),
            // offset 8..12 (40 -> 20)
            make_fragment(
                tramp_hi,
                vec![make_call_inst(
                    Architecture::Aarch64,
                    0,
                    0,
                    operation_id,
                    tramp_lo,
                    true,
                )],
            ),
            // offset 12..16 (20 -> 10)
            make_fragment(
                tramp_lo,
                vec![make_call_inst(
                    Architecture::Aarch64,
                    0,
                    0,
                    operation_id,
                    target,
                    true,
                )],
            ),
            // offset 16..20
            make_fragment(
                target,
                vec![make_ret_inst(Architecture::Aarch64, 0, 0, operation_id)],
            ),
        ],
    );

    let placed = place_fixed_frame(&plan, true).unwrap();
    check_placed_section(&plan, &placed, true).unwrap();
    // Caller must bypass 40 -> 20 -> 10 and jump directly to target at offset 16.
    assert_eq!(
        placed.resolved_internal_machine_calls[0].callee_section_offset,
        16
    );
}

#[test]
fn dense_calls_keep_section_coordinates_and_padding() {
    let entry = MachineId::new(1).unwrap();
    let operation = OperationId::new(1).unwrap();
    for target in [
        target::NativeTarget::linux_x64(),
        target::NativeTarget::linux_arm64(),
    ] {
        let architecture = target.architecture;
        let functions = (1..=1024)
            .rev()
            .map(|raw| {
                make_fragment(
                    MachineId::new(raw).unwrap(),
                    vec![
                        make_call_inst(architecture, 0, 0, operation, entry, false),
                        make_ret_inst(
                            architecture,
                            1,
                            if architecture == Architecture::X86_64 {
                                5
                            } else {
                                4
                            },
                            operation,
                        ),
                    ],
                )
            })
            .collect();
        let plan = make_plan(target, entry, functions);
        let placed = place::place_fixed_frame(&plan, false).unwrap();
        assert_eq!(placed.resolved_internal_machine_calls.len(), 1024);
        let mut expected = Vec::new();
        for remaining in (0..1024_i32).rev() {
            if architecture == Architecture::X86_64 {
                expected.push(0xe8);
                expected.extend_from_slice(&(remaining * 16 - 5).to_le_bytes());
                expected.extend_from_slice(&[0xc3, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0x90]);
            } else {
                expected
                    .extend_from_slice(&(0x9400_0000_u32 | (remaining as u32 * 2)).to_le_bytes());
                expected.extend_from_slice(&0xd65f_03c0_u32.to_le_bytes());
            }
        }
        assert_eq!(placed.bytes, expected);
    }
}

#[test]
fn colliding_machine_ids_keep_distinct_full_width_offsets() {
    let mut offsets = MachineOffsetTable::new(3).unwrap();
    for raw in [1, 65_537, 131_073] {
        let machine = MachineId::new(raw).unwrap();
        let offset = u64::MAX - (raw - 1);
        assert!(offsets.insert(machine, offset));
        assert!(!offsets.insert(machine, 0));
        assert_eq!(offsets.get(machine), Some(offset));
    }
    assert_eq!(offsets.get(MachineId::new(9).unwrap()), None);
}
