// Unit tests for target frame layout geometry, unwind custody, red-zone residency, local padding/overlays, probes, and scalar/RISC-V frame planners.

use super::{
    CalleeSaveFrameSlot, FrameAbiPreservationConvention, FrameContinuationCustody,
    FramePreservationPlacement, FrameUnwindPolicy, MAX_FRAME_BYTES, ReturnAddressFrameCustody,
    TargetFrameLayoutError, TargetFrameLayoutPolicy, call_site_stack_contract, frame_unwind_policy,
    function_layout, minimal_aligned_extent, resolve_target_frame_constants,
    save_region_is_disjoint, stack_commit_granule_bytes,
};
use target::NativeTarget;

macro_rules! row {
    ($a:expr => $b:expr) => {
        ($a, $b)
    };
}

macro_rules! t {
    ($target:expr => $abi:ident => $c:expr => $d:expr) => {
        ($target, FrameAbiPreservationConvention::$abi, $c, $d)
    };
    ($target:expr => $abi:ident => $c:expr) => {
        ($target, FrameAbiPreservationConvention::$abi, $c)
    };
}

#[derive(Clone, Copy)]
enum CaseShape {
    Bare,
    Call,
    Link,
}

fn frame_with_saves(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    abi: FrameAbiPreservationConvention,
    contains_call: bool,
    writes_link_register: bool,
    outgoing_arguments: &[selected_instructions::SelectedOutgoingArgumentSlot],
    local_storage: &[selected_instructions::SelectedLocalStorageSlot],
    callee_save_area_bytes: u64,
    callee_save_slots: Vec<CalleeSaveFrameSlot>,
) -> Result<machine_code::FunctionTargetFrameLayout, TargetFrameLayoutError> {
    function_layout(
        resolve_target_frame_constants(environment, abi)?,
        TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
        semantic_vocabulary::MachineId::new(1).unwrap(),
        contains_call.then_some(if abi == FrameAbiPreservationConvention::MicrosoftX64 {
            32
        } else {
            0
        }),
        writes_link_register,
        false,
        outgoing_arguments,
        local_storage,
        &[],
        Vec::new(),
        callee_save_area_bytes,
        callee_save_slots,
    )
}

fn frame(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    abi: FrameAbiPreservationConvention,
    shape: CaseShape,
    storage: (
        &[selected_instructions::SelectedOutgoingArgumentSlot],
        &[selected_instructions::SelectedLocalStorageSlot],
    ),
) -> Result<machine_code::FunctionTargetFrameLayout, TargetFrameLayoutError> {
    let (outgoing_arguments, local_storage) = storage;
    frame_with_saves(
        environment,
        abi,
        matches!(shape, CaseShape::Call),
        matches!(shape, CaseShape::Link),
        outgoing_arguments,
        local_storage,
        0,
        Vec::new(),
    )
}

#[test]
fn call_site_contract_binds_the_declared_convention_alignment() {
    for (target, abi, residue) in [
        (
            NativeTarget::linux_x64(),
            FrameAbiPreservationConvention::SystemVAMD64,
            8,
        ),
        (
            NativeTarget::windows_x64(),
            FrameAbiPreservationConvention::MicrosoftX64,
            8,
        ),
        (
            NativeTarget::uefi_x64(),
            FrameAbiPreservationConvention::MicrosoftX64,
            8,
        ),
        (
            NativeTarget::linux_arm64(),
            FrameAbiPreservationConvention::Aapcs64,
            0,
        ),
        (
            NativeTarget::macos_arm64(),
            FrameAbiPreservationConvention::DarwinAapcs64,
            0,
        ),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let contract = call_site_stack_contract(&environment, abi).unwrap();
        assert_eq!(
            contract.stack_alignment_bytes,
            register_environment::selected_abi_preservation(&environment)
                .unwrap()
                .convention
                .stack_alignment,
            "{target:?}"
        );
        assert_eq!(contract.entry_residue_bytes, residue, "{target:?}");
    }
}

#[test]
fn call_site_contract_fails_closed_on_undeclared_pairs() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    for abi in [
        FrameAbiPreservationConvention::Aapcs64,
        FrameAbiPreservationConvention::DarwinAapcs64,
    ] {
        assert_eq!(call_site_stack_contract(&environment, abi), None, "{abi:?}");
    }
}

#[test]
fn stack_commit_matrix_declares_one_row_per_supported_pair() {
    for (target, expected) in [
        (NativeTarget::linux_x64(), 4_096),
        (NativeTarget::windows_x64(), 4_096),
        (NativeTarget::uefi_x64(), 4_096),
        (NativeTarget::linux_arm64(), 4_096),
        (NativeTarget::macos_arm64(), 16_384),
        (NativeTarget::macos_x64(), 4_096),
    ] {
        assert_eq!(
            stack_commit_granule_bytes(target),
            Some(expected),
            "{target:?}"
        );
    }
}

#[test]
fn windows_arm64_commits_stack_in_four_kibibyte_pages() {
    assert_eq!(
        stack_commit_granule_bytes(NativeTarget::windows_arm64()),
        Some(4_096)
    );
}

#[test]
fn unwind_matrix_declares_one_row_per_supported_pair() {
    let caller_stack = FrameContinuationCustody::CallerActivationStack {
        return_address_size_bytes: 8,
    };
    let link = FrameContinuationCustody::LinkRegister {
        view: "x30",
        saved_size_bytes: 8,
    };
    for (target, expected) in [
        (
            NativeTarget::linux_x64(),
            FrameUnwindPolicy {
                abi: FrameAbiPreservationConvention::SystemVAMD64,
                stack_pointer_view: "rsp",
                continuation: caller_stack,
                preservation: FramePreservationPlacement::AboveLocals,
            },
        ),
        (
            NativeTarget::macos_x64(),
            FrameUnwindPolicy {
                abi: FrameAbiPreservationConvention::SystemVAMD64,
                stack_pointer_view: "rsp",
                continuation: caller_stack,
                preservation: FramePreservationPlacement::AboveLocals,
            },
        ),
        (
            NativeTarget::windows_x64(),
            FrameUnwindPolicy {
                abi: FrameAbiPreservationConvention::MicrosoftX64,
                stack_pointer_view: "rsp",
                continuation: caller_stack,
                preservation: FramePreservationPlacement::AboveLocals,
            },
        ),
        (
            NativeTarget::uefi_x64(),
            FrameUnwindPolicy {
                abi: FrameAbiPreservationConvention::MicrosoftX64,
                stack_pointer_view: "rsp",
                continuation: caller_stack,
                preservation: FramePreservationPlacement::AboveLocals,
            },
        ),
        (
            NativeTarget::linux_arm64(),
            FrameUnwindPolicy {
                abi: FrameAbiPreservationConvention::Aapcs64,
                stack_pointer_view: "sp",
                continuation: link,
                preservation: FramePreservationPlacement::AboveLocals,
            },
        ),
        (
            NativeTarget::macos_arm64(),
            FrameUnwindPolicy {
                abi: FrameAbiPreservationConvention::DarwinAapcs64,
                stack_pointer_view: "sp",
                continuation: link,
                preservation: FramePreservationPlacement::AboveLocals,
            },
        ),
    ] {
        assert_eq!(frame_unwind_policy(target), Some(expected), "{target:?}");
    }
}

#[test]
fn windows_arm64_unwinds_through_the_link_register_with_x18_reserved() {
    assert_eq!(
        frame_unwind_policy(NativeTarget::windows_arm64()),
        Some(FrameUnwindPolicy {
            abi: FrameAbiPreservationConvention::DarwinAapcs64,
            stack_pointer_view: "sp",
            continuation: FrameContinuationCustody::LinkRegister {
                view: "x30",
                saved_size_bytes: 8,
            },
            preservation: FramePreservationPlacement::BelowLocals,
        })
    );
}

#[test]
fn continuation_admits_only_its_own_custody_family() {
    let caller_stack = FrameContinuationCustody::CallerActivationStack {
        return_address_size_bytes: 8,
    };
    let link = FrameContinuationCustody::LinkRegister {
        view: "x30",
        saved_size_bytes: 8,
    };
    let view = register_model::RegisterViewId(7);
    assert!(
        caller_stack.admits(ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: 0,
            size_bytes: 8,
        })
    );
    assert!(!caller_stack.admits(ReturnAddressFrameCustody::LiveLinkRegister { view }));
    assert!(
        !caller_stack.admits(ReturnAddressFrameCustody::SavedLinkRegister {
            view,
            frame_offset_bytes: 0,
            size_bytes: 8,
        })
    );
    assert!(link.admits(ReturnAddressFrameCustody::LiveLinkRegister { view }));
    assert!(link.admits(ReturnAddressFrameCustody::SavedLinkRegister {
        view,
        frame_offset_bytes: 0,
        size_bytes: 8,
    }));
    assert!(
        !link.admits(ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: 0,
            size_bytes: 8,
        })
    );
}

#[test]
fn saves_cannot_overlap_the_outgoing_abi_area_or_escape_storage() {
    assert!(save_region_is_disjoint(8, 8, 8, 4, 16));
    assert!(!save_region_is_disjoint(4, 8, 8, 4, 12));
    assert!(save_region_is_disjoint(32, 8, 8, 32, 40));
    assert!(save_region_is_disjoint(48, 16, 16, 32, 64));
    for (offset, size, alignment, end) in [
        (24, 8, 8, 40),
        (32, 16, 8, 40),
        (33, 8, 8, 48),
        (32, 8, 0, 40),
        (32, 0, 8, 40),
        (u64::MAX - 7, 16, 8, u64::MAX),
    ] {
        assert!(!save_region_is_disjoint(offset, size, alignment, 32, end));
    }
}

#[test]
fn submitted_padding_must_be_minimal_and_have_the_abi_residue() {
    assert!(minimal_aligned_extent(9, 16, 8, 0));
    assert!(minimal_aligned_extent(16, 24, 16, 8));
    assert!(!minimal_aligned_extent(9, 8, 8, 0));
    assert!(!minimal_aligned_extent(9, 24, 8, 0));
    assert!(!minimal_aligned_extent(16, 16, 16, 8));
    assert!(!minimal_aligned_extent(u64::MAX, 0, 16, 0));
    assert!(minimal_aligned_extent(u64::MAX - 7, u64::MAX - 7, 16, 8));
}

#[test]
fn compiler_spill_slots_expand_final_frame_without_aliasing_outgoing_or_other_locals() {
    for target in [
        NativeTarget::windows_x64(),
        NativeTarget::linux_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let abi = register_environment::selected_abi_preservation(&environment)
            .unwrap()
            .kind;
        let slots = [0, 1].map(spill);
        let layout = function_layout(
            resolve_target_frame_constants(&environment, abi).unwrap(),
            TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
            semantic_vocabulary::MachineId::new(1).unwrap(),
            Some(if abi == FrameAbiPreservationConvention::MicrosoftX64 {
                32
            } else {
                0
            }),
            false,
            false,
            &[],
            &slots,
            &[],
            Vec::new(),
            0,
            Vec::new(),
        )
        .unwrap();
        let [first, second] = layout.local_storage_slots.as_slice() else {
            panic!("expected a frame slot for each of the two spilled registers");
        };
        assert!(first.frame_offset_bytes >= layout.outgoing_abi_area.byte_size);
        assert_eq!(second.frame_offset_bytes, first.frame_offset_bytes + 8);
        assert!(second.frame_offset_bytes + 8 <= layout.frame_size_bytes);
        assert_eq!(
            [first.id, second.id],
            [slots[0].id, slots[1].id],
            "each spill offset belongs to the register whose value it holds"
        );
        assert!(
            function_layout(
                resolve_target_frame_constants(&environment, abi).unwrap(),
                TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
                semantic_vocabulary::MachineId::new(1).unwrap(),
                Some(if abi == FrameAbiPreservationConvention::MicrosoftX64 {
                    32
                } else {
                    0
                }),
                false,
                false,
                &[],
                &[slots[0].clone(), slots[0].clone()],
                &[],
                Vec::new(),
                0,
                Vec::new()
            )
            .is_err()
        );
    }
}

#[test]
fn owned_overaligned_homes_keep_fixed_x64_stack_geometry() {
    use selected_instructions::{
        LocalStorageSlotId, OutgoingArgumentSlotId, OutgoingArgumentSlotRole,
        SelectedLocalStorageSlot, SelectedOutgoingArgumentSlot,
    };
    use semantic_vocabulary::{OperationId, PlaceId};
    for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let abi = register_environment::selected_abi_preservation(&environment)
            .unwrap()
            .kind;
        let outgoing = SelectedOutgoingArgumentSlot {
            id: OutgoingArgumentSlotId {
                role: OutgoingArgumentSlotRole::ValueCopy,
                invocation_site: OperationId::new(11).unwrap().into(),
                argument_index: 0,
            },
            byte_size: 32,
            alignment: 32,
            abi_stack_byte_offset: if target == NativeTarget::windows_x64() {
                32
            } else {
                0
            },
        };
        let local = SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Structural {
                operation: OperationId::new(12).unwrap(),
                place: PlaceId::new(1).unwrap(),
            },
            byte_size: 64,
            alignment: 64,
            reason: selected_instructions::StackSlotReason::for_test_slot(
                LocalStorageSlotId::Structural {
                    operation: OperationId::new(12).unwrap(),
                    place: PlaceId::new(1).unwrap(),
                },
            ),
        };
        let layout = frame(
            &environment,
            abi,
            CaseShape::Call,
            (
                std::slice::from_ref(&outgoing),
                std::slice::from_ref(&local),
            ),
        )
        .unwrap();
        assert_eq!(layout.abi_stack_alignment_bytes, 16);
        assert_eq!(layout.frame_size_bytes % 16, 8);
        assert_eq!(layout.red_zone_resident_bytes, 0);
        let placed = &layout.local_storage_slots[0];
        let outgoing_end = u64::from(outgoing.abi_stack_byte_offset)
            + u64::from(outgoing.reserved_byte_size(16).unwrap());
        assert!(placed.frame_offset_bytes >= outgoing_end);
        assert!(
            placed.frame_offset_bytes + placed.reserved_size_bytes(16) <= layout.frame_size_bytes
        );
        for (start, size, alignment, reserved) in [
            (
                u64::from(outgoing.abi_stack_byte_offset),
                32_u64,
                32_u64,
                u64::from(outgoing.reserved_byte_size(16).unwrap()),
            ),
            (
                placed.frame_offset_bytes,
                64,
                64,
                placed.reserved_size_bytes(16),
            ),
        ] {
            for stack_residue in (0..alignment).step_by(16) {
                let base = stack_residue + start;
                let address = (base + alignment - 1) & !(alignment - 1);
                assert_eq!(address % alignment, 0);
                assert!(address >= base && address + size <= base + reserved);
            }
        }
        let mut invalid = outgoing;
        invalid.id.role = OutgoingArgumentSlotRole::Argument;
        assert_eq!(
            frame(&environment, abi, CaseShape::Call, (&[invalid], &[])),
            Err(TargetFrameLayoutError::NonCanonicalLayout),
        );
    }
}

#[test]
fn narrow_outgoing_payload_aligns_preservation_without_activation_locals() {
    for (target, abi, stack_offset, save_name) in [
        t!(NativeTarget::linux_x64() => SystemVAMD64 => 0 => "rbx"),
        t!(NativeTarget::windows_x64() => MicrosoftX64 => 32 => "rbx"),
        t!(NativeTarget::linux_arm64() => Aapcs64 => 0 => "x19"),
        t!(NativeTarget::macos_arm64() => DarwinAapcs64 => 0 => "x19"),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let outgoing = selected_instructions::SelectedOutgoingArgumentSlot {
            id: selected_instructions::OutgoingArgumentSlotId {
                role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                invocation_site: semantic_vocabulary::OperationId::new(11).unwrap().into(),
                argument_index: 8,
            },
            byte_size: 4,
            alignment: 4,
            abi_stack_byte_offset: stack_offset,
        };
        let save = CalleeSaveFrameSlot {
            abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(0),
            storage_view: environment
                .physical()
                .model()
                .view_named(save_name)
                .unwrap()
                .id,
            frame_offset_bytes: 0,
            size_bytes: 8,
            alignment_bytes: 8,
        };
        let layout = frame_with_saves(
            &environment,
            abi,
            true,
            false,
            std::slice::from_ref(&outgoing),
            &[],
            8,
            vec![save],
        )
        .unwrap();
        let outgoing_end = u64::from(stack_offset) + 4;
        assert_eq!(layout.outgoing_abi_area.byte_size, outgoing_end);
        assert!(layout.local_storage_slots.is_empty());
        let saved = &layout.callee_save_slots[0];
        let expected_offset = match target.architecture {
            target::Architecture::X86_64 => layout.frame_size_bytes - saved.size_bytes,
            target::Architecture::Aarch64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64
            | target::Architecture::Alpha
            | target::Architecture::Riscv64 => outgoing_end + 4,
        };
        assert_eq!(saved.frame_offset_bytes, expected_offset);
        assert!(saved.frame_offset_bytes >= outgoing_end + 4);
        assert!(
            saved
                .frame_offset_bytes
                .is_multiple_of(saved.alignment_bytes)
        );
        assert!(saved.frame_offset_bytes + saved.size_bytes <= layout.frame_size_bytes);

        let without_save = frame(&environment, abi, CaseShape::Call, (&[outgoing], &[])).unwrap();
        assert_eq!(without_save.outgoing_abi_area.byte_size, outgoing_end);
        assert!(without_save.callee_save_slots.is_empty());
    }
}

#[test]
fn activation_locals_are_not_outgoing_abi_storage_on_any_host() {
    let id = selected_instructions::LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(7).unwrap(),
        place: semantic_vocabulary::PlaceId::new(11).unwrap(),
    };
    let local = selected_instructions::SelectedLocalStorageSlot {
        id,
        byte_size: 24,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(id),
    };
    for target in [
        NativeTarget::windows_x64(),
        NativeTarget::linux_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let abi = register_environment::selected_abi_preservation(&environment)
            .unwrap()
            .kind;
        let layout = frame(
            &environment,
            abi,
            CaseShape::Call,
            (&[], std::slice::from_ref(&local)),
        )
        .unwrap();
        let outgoing = if abi == FrameAbiPreservationConvention::MicrosoftX64 {
            32
        } else {
            0
        };
        assert_eq!(layout.outgoing_abi_area.byte_size, outgoing);
        assert_eq!(layout.local_storage_slots[0].id, id);
        assert_eq!(layout.local_storage_slots[0].frame_offset_bytes, outgoing);
        assert_eq!(layout.local_storage_slots[0].size_bytes, 24);
        assert!(layout.frame_size_bytes >= outgoing + 24);
        assert!(
            frame(
                &environment,
                abi,
                CaseShape::Call,
                (&[], &[local.clone(), local.clone()])
            )
            .is_err()
        );
    }
}

#[test]
fn outgoing_pointer_slots_reserve_storage_on_every_host_abi() {
    for (target, abi, offset) in [
        t!(NativeTarget::windows_x64() => MicrosoftX64 => 32),
        t!(NativeTarget::linux_x64() => SystemVAMD64 => 0),
        t!(NativeTarget::linux_arm64() => Aapcs64 => 0),
        t!(NativeTarget::macos_arm64() => DarwinAapcs64 => 0),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let slot = selected_instructions::SelectedOutgoingArgumentSlot {
            id: selected_instructions::OutgoingArgumentSlotId {
                role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                invocation_site: semantic_vocabulary::OperationId::new(11).unwrap().into(),
                argument_index: 8,
            },
            byte_size: 8,
            alignment: 8,
            abi_stack_byte_offset: offset,
        };
        let layout = frame(
            &environment,
            abi,
            CaseShape::Call,
            (std::slice::from_ref(&slot), &[]),
        )
        .unwrap();
        assert_eq!(layout.outgoing_abi_area.byte_size, u64::from(offset) + 8);
        assert!(layout.frame_size_bytes >= u64::from(offset) + 8);
        assert!(frame(&environment, abi, CaseShape::Bare, (&[slot], &[])).is_err());
    }
}

/// Frame planning itself refuses outgoing arguments of one call that share
/// stack bytes or an id; default builds no longer replay the layout.
#[test]
fn outgoing_slots_of_one_call_cannot_share_bytes_or_an_id() {
    let target = NativeTarget::linux_x64();
    let abi = FrameAbiPreservationConvention::SystemVAMD64;
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let slot = |site: u64, argument_index, abi_stack_byte_offset| {
        selected_instructions::SelectedOutgoingArgumentSlot {
            id: selected_instructions::OutgoingArgumentSlotId {
                role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                invocation_site: semantic_vocabulary::OperationId::new(site).unwrap().into(),
                argument_index,
            },
            byte_size: 8,
            alignment: 8,
            abi_stack_byte_offset,
        }
    };
    let place = |slots: &[selected_instructions::SelectedOutgoingArgumentSlot]| {
        frame(&environment, abi, CaseShape::Call, (slots, &[]))
    };
    let separate = place(&[slot(11, 6, 0), slot(11, 7, 8)]).unwrap();
    assert_eq!(separate.outgoing_abi_area.byte_size, 16);
    // Two calls reuse the same outgoing bytes.
    assert!(place(&[slot(11, 6, 0), slot(12, 6, 0)]).is_ok());
    assert_eq!(
        place(&[slot(11, 6, 0), slot(11, 7, 0)]),
        Err(TargetFrameLayoutError::NonCanonicalLayout)
    );
    assert_eq!(
        place(&[slot(11, 6, 0), slot(11, 6, 8)]),
        Err(TargetFrameLayoutError::NonCanonicalLayout)
    );
}

#[test]
fn large_frames_commit_through_an_exact_probe_roster() {
    let local = selected_instructions::SelectedLocalStorageSlot {
        id: selected_instructions::LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(7).unwrap(),
            place: semantic_vocabulary::PlaceId::new(11).unwrap(),
        },
        byte_size: 5_000,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(
            selected_instructions::LocalStorageSlotId::Structural {
                operation: semantic_vocabulary::OperationId::new(7).unwrap(),
                place: semantic_vocabulary::PlaceId::new(11).unwrap(),
            },
        ),
    };
    for (target, abi, interval, touches) in [
        t!(NativeTarget::linux_x64() => SystemVAMD64 => 4_096_u64 => 2_u32),
        t!(NativeTarget::windows_x64() => MicrosoftX64 => 4_096 => 2),
        t!(NativeTarget::uefi_x64() => MicrosoftX64 => 4_096 => 2),
        t!(NativeTarget::linux_arm64() => Aapcs64 => 4_096 => 2),
        t!(NativeTarget::macos_arm64() => DarwinAapcs64 => 16_384 => 0),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let layout = frame(
            &environment,
            abi,
            CaseShape::Bare,
            (&[], std::slice::from_ref(&local)),
        )
        .unwrap();
        assert_eq!(layout.stack_probe.interval_bytes, interval, "{target:?}");
        assert_eq!(layout.stack_probe.touches, touches, "{target:?}");
        let small = selected_instructions::SelectedLocalStorageSlot {
            byte_size: 24,
            ..local.clone()
        };
        let small_layout = frame(
            &environment,
            abi,
            CaseShape::Bare,
            (&[], std::slice::from_ref(&small)),
        )
        .unwrap();
        assert_eq!(
            small_layout.stack_probe.interval_bytes, interval,
            "{target:?}"
        );
        assert_eq!(small_layout.stack_probe.touches, 0, "{target:?}");
    }
}

#[test]
fn frames_past_the_shared_displacement_reach_are_refused_by_name() {
    for (target, abi) in [
        row!(NativeTarget::linux_x64() => FrameAbiPreservationConvention::SystemVAMD64),
        row!(NativeTarget::windows_x64() => FrameAbiPreservationConvention::MicrosoftX64),
        row!(NativeTarget::linux_arm64() => FrameAbiPreservationConvention::Aapcs64),
        row!(NativeTarget::macos_arm64() => FrameAbiPreservationConvention::DarwinAapcs64),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let layout = |byte_size: u32| {
            frame(
                &environment,
                abi,
                CaseShape::Bare,
                (
                    &[],
                    &[selected_instructions::SelectedLocalStorageSlot {
                        id: selected_instructions::LocalStorageSlotId::Structural {
                            operation: semantic_vocabulary::OperationId::new(7).unwrap(),
                            place: semantic_vocabulary::PlaceId::new(11).unwrap(),
                        },
                        byte_size,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(
                            selected_instructions::LocalStorageSlotId::Structural {
                                operation: semantic_vocabulary::OperationId::new(7).unwrap(),
                                place: semantic_vocabulary::PlaceId::new(11).unwrap(),
                            },
                        ),
                    }],
                ),
            )
        };
        assert!(layout(33_554_440).unwrap().frame_size_bytes >= 33_554_440);
        assert!(layout(0x7fff_f000).unwrap().frame_size_bytes <= MAX_FRAME_BYTES);
        assert!(matches!(
            layout(0x8000_0000),
            Err(TargetFrameLayoutError::FrameExceedsAddressableExtent {
                machine_id: 1,
                frame_size_bytes,
                outgoing_bytes,
                largest_local: Some((
                    selected_instructions::LocalStorageSlotId::Structural { operation, place },
                    0x8000_0000,
                )),
            }) if frame_size_bytes > MAX_FRAME_BYTES
                && outgoing_bytes == 0
                && operation.get() == 7
                && place.get() == 11
        ));
    }
}

#[test]
fn system_v_leaf_spill_storage_inside_the_red_zone_commits_nothing() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    for slots in [
        vec![spill(0)],
        vec![spill(0), spill(1), spill(2)],
        (0..16).map(spill).collect::<Vec<_>>(),
    ] {
        let extent = u64::try_from(slots.len()).unwrap() * 8;
        let layout = frame(
            &environment,
            FrameAbiPreservationConvention::SystemVAMD64,
            CaseShape::Bare,
            (&[], &slots),
        )
        .unwrap();
        assert_eq!(layout.frame_size_bytes, extent);
        assert_eq!(layout.red_zone_resident_bytes, extent);
        assert_eq!(
            layout.return_address,
            ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 0,
                size_bytes: 8,
            }
        );
        assert_eq!(layout.stack_probe.touches, 0);
    }
    let over: Vec<_> = (0..17).map(spill).collect();
    let layout = frame(
        &environment,
        FrameAbiPreservationConvention::SystemVAMD64,
        CaseShape::Bare,
        (&[], &over),
    )
    .unwrap();
    assert_eq!(layout.red_zone_resident_bytes, 0);
    assert_eq!(layout.frame_size_bytes, 136);
    assert_eq!(
        layout.return_address,
        ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: 136,
            size_bytes: 8,
        }
    );
}

#[test]
fn red_zone_residency_requires_leaf_spill_only_sysv_storage() {
    let structural = selected_instructions::SelectedLocalStorageSlot {
        id: selected_instructions::LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(7).unwrap(),
            place: semantic_vocabulary::PlaceId::new(11).unwrap(),
        },
        byte_size: 8,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(
            selected_instructions::LocalStorageSlotId::Structural {
                operation: semantic_vocabulary::OperationId::new(7).unwrap(),
                place: semantic_vocabulary::PlaceId::new(11).unwrap(),
            },
        ),
    };
    let sysv =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    for (contains_call, locals, save_area, saves) in [
        (true, vec![spill(0)], 0, Vec::new()),
        (false, vec![structural.clone()], 0, Vec::new()),
        (false, vec![spill(0), structural.clone()], 0, Vec::new()),
        (
            false,
            vec![spill(0)],
            8,
            vec![CalleeSaveFrameSlot {
                abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(0),
                storage_view: sysv.physical().model().view_named("rbx").unwrap().id,
                frame_offset_bytes: 0,
                size_bytes: 8,
                alignment_bytes: 8,
            }],
        ),
    ] {
        let layout = frame_with_saves(
            &sysv,
            FrameAbiPreservationConvention::SystemVAMD64,
            contains_call,
            false,
            &[],
            &locals,
            save_area,
            saves,
        )
        .unwrap();
        assert_eq!(layout.red_zone_resident_bytes, 0, "{locals:?}");
        assert!(layout.frame_size_bytes != 0);
        assert_eq!(
            layout.return_address,
            ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: layout.frame_size_bytes,
                size_bytes: 8,
            }
        );
    }
    for (target, abi) in [
        row!(NativeTarget::windows_x64() => FrameAbiPreservationConvention::MicrosoftX64),
        row!(NativeTarget::uefi_x64() => FrameAbiPreservationConvention::MicrosoftX64),
        row!(NativeTarget::linux_arm64() => FrameAbiPreservationConvention::Aapcs64),
        row!(NativeTarget::macos_arm64() => FrameAbiPreservationConvention::DarwinAapcs64),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let layout = frame(&environment, abi, CaseShape::Bare, (&[], &[spill(0)])).unwrap();
        assert_eq!(layout.red_zone_resident_bytes, 0, "{target:?}");
        assert!(layout.frame_size_bytes != 0, "{target:?}");
    }
    let empty = frame(
        &sysv,
        FrameAbiPreservationConvention::SystemVAMD64,
        CaseShape::Bare,
        (&[], &[]),
    )
    .unwrap();
    assert_eq!(empty.frame_size_bytes, 0);
    assert_eq!(empty.red_zone_resident_bytes, 0);

    // Leaf functions whose body writes below `rsp` (e.g. `TemporaryBytesV1` for
    // directed-rounding floats or `pushfq`) must commit their frame so those
    // temporary bytes cannot overwrite live red-zone spill slots.
    let committed_temp = function_layout(
        resolve_target_frame_constants(&sysv, FrameAbiPreservationConvention::SystemVAMD64)
            .unwrap(),
        TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
        semantic_vocabulary::MachineId::new(1).unwrap(),
        None,
        false,
        true,
        &[],
        &[spill(0), spill(1)],
        &[],
        Vec::new(),
        0,
        Vec::new(),
    )
    .unwrap();
    assert_eq!(committed_temp.frame_size_bytes, 16);
    assert_eq!(committed_temp.red_zone_resident_bytes, 0);
    assert_eq!(
        committed_temp.return_address,
        ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: 16,
            size_bytes: 8,
        }
    );

    // 16-byte ABI-aligned spills stay red-zone resident (24 bytes keeps
    // `entry_rsp - 24` 16-byte aligned), while >16-byte over-aligned spills
    // commit their frame to match `encoding-admission`'s over-aligned slot rule.
    let aligned_16_spill = selected_instructions::SelectedLocalStorageSlot {
        id: selected_instructions::LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(0),
        },
        byte_size: 16,
        alignment: 16,
        reason: selected_instructions::StackSlotReason::for_test_slot(
            selected_instructions::LocalStorageSlotId::Spill {
                register: selected_instructions::VirtualRegisterId(0),
            },
        ),
    };
    let layout_16 = frame(
        &sysv,
        FrameAbiPreservationConvention::SystemVAMD64,
        CaseShape::Bare,
        (&[], &[aligned_16_spill]),
    )
    .unwrap();
    assert_eq!(layout_16.frame_size_bytes, 24);
    assert_eq!(layout_16.red_zone_resident_bytes, 24);

    let over_aligned_spill = selected_instructions::SelectedLocalStorageSlot {
        id: selected_instructions::LocalStorageSlotId::Spill {
            register: selected_instructions::VirtualRegisterId(0),
        },
        byte_size: 32,
        alignment: 32,
        reason: selected_instructions::StackSlotReason::for_test_slot(
            selected_instructions::LocalStorageSlotId::Spill {
                register: selected_instructions::VirtualRegisterId(0),
            },
        ),
    };
    let layout_32 = frame(
        &sysv,
        FrameAbiPreservationConvention::SystemVAMD64,
        CaseShape::Bare,
        (&[], &[over_aligned_spill]),
    )
    .unwrap();
    assert_eq!(layout_32.frame_size_bytes, 56);
    assert_eq!(layout_32.red_zone_resident_bytes, 0);
    assert_eq!(
        layout_32.return_address,
        ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: 56,
            size_bytes: 8,
        }
    );
}

#[test]
fn unwind_matrix_fails_closed_on_conventions_the_pair_does_not_declare() {
    for (target, abi) in [
        row!(NativeTarget::linux_x64() => FrameAbiPreservationConvention::MicrosoftX64),
        row!(NativeTarget::windows_x64() => FrameAbiPreservationConvention::SystemVAMD64),
        row!(NativeTarget::uefi_x64() => FrameAbiPreservationConvention::SystemVAMD64),
        row!(NativeTarget::linux_arm64() => FrameAbiPreservationConvention::DarwinAapcs64),
        row!(NativeTarget::macos_arm64() => FrameAbiPreservationConvention::Aapcs64),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        assert_eq!(
            frame(&environment, abi, CaseShape::Bare, (&[], &[])),
            Err(TargetFrameLayoutError::UnsupportedTarget),
            "{target:?} must refuse the foreign convention {abi:?}"
        );
    }
}

#[test]
fn private_windows_calls_align_the_stack_without_shadow_space_or_a_red_zone() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let layout = function_layout(
        resolve_target_frame_constants(&environment, FrameAbiPreservationConvention::MicrosoftX64)
            .unwrap(),
        TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
        semantic_vocabulary::MachineId::new(1).unwrap(),
        Some(0),
        false,
        false,
        &[],
        &[],
        &[],
        Vec::new(),
        0,
        Vec::new(),
    )
    .unwrap();
    assert_eq!(layout.frame_size_bytes, 8);
    assert_eq!(layout.outgoing_abi_area.shadow_bytes, 0);
    assert_eq!(layout.red_zone_resident_bytes, 0);
}

#[test]
fn windows_frames_separate_shadow_space_from_preservation_storage() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    for (area, extent) in [(0, 0), (8, 8), (16, 24)] {
        let layout = frame_with_saves(
            &environment,
            FrameAbiPreservationConvention::MicrosoftX64,
            false,
            false,
            &[],
            &[],
            area,
            Vec::new(),
        )
        .unwrap();
        assert_eq!(layout.frame_size_bytes, extent);
        assert_eq!(layout.outgoing_abi_area.byte_size, 0);
        assert_eq!(layout.outgoing_abi_area.shadow_bytes, 0);
        assert_eq!(
            layout.return_address,
            ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: extent,
                size_bytes: 8,
            }
        );
    }
    for (area, expected_extent) in [(0, 40), (8, 40), (16, 56)] {
        let slots = if area == 0 {
            Vec::new()
        } else {
            vec![CalleeSaveFrameSlot {
                abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(0),
                storage_view: environment.physical().model().view_named("rbx").unwrap().id,
                frame_offset_bytes: 0,
                size_bytes: area,
                alignment_bytes: 8,
            }]
        };
        let layout = frame_with_saves(
            &environment,
            FrameAbiPreservationConvention::MicrosoftX64,
            true,
            false,
            &[],
            &[],
            area,
            slots,
        )
        .unwrap();
        assert_eq!(layout.outgoing_abi_area.byte_size, 32);
        assert_eq!(layout.outgoing_abi_area.shadow_bytes, 32);
        assert_eq!(layout.frame_size_bytes, expected_extent);
        assert!(
            layout
                .callee_save_slots
                .iter()
                .all(|slot| slot.frame_offset_bytes == expected_extent - area
                    && slot.frame_offset_bytes >= 32)
        );
    }
    assert_eq!(
        frame_with_saves(
            &environment,
            FrameAbiPreservationConvention::MicrosoftX64,
            true,
            false,
            &[],
            &[],
            u64::MAX,
            Vec::new()
        ),
        Err(TargetFrameLayoutError::GeometryOverflow)
    );
}

#[test]
fn windows_arm64_keeps_saves_and_link_below_large_locals() {
    // 100 spill slots put the locals past the 504 bytes a Windows ARM64
    // unwind code can reach, so the saves must sit below them.
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_arm64())
            .unwrap();
    let model = environment.physical().model();
    let link = model.view_named("x30").unwrap().id;
    let x19 = model.view_named("x19").unwrap().id;
    let locals = (0..100).map(spill).collect::<Vec<_>>();
    let save = CalleeSaveFrameSlot {
        abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(0),
        storage_view: x19,
        frame_offset_bytes: 0,
        size_bytes: 8,
        alignment_bytes: 8,
    };
    let layout = frame_with_saves(
        &environment,
        FrameAbiPreservationConvention::DarwinAapcs64,
        true,
        false,
        &[],
        &locals,
        8,
        vec![save],
    )
    .unwrap();
    assert_eq!(layout.callee_save_slots[0].frame_offset_bytes, 0);
    assert_eq!(
        layout.return_address,
        ReturnAddressFrameCustody::SavedLinkRegister {
            view: link,
            frame_offset_bytes: 8,
            size_bytes: 8,
        }
    );
    assert_eq!(layout.local_storage_slots[0].frame_offset_bytes, 16);
    assert_eq!(
        layout.local_storage_slots[99].frame_offset_bytes,
        16 + 99 * 8
    );
    assert_eq!(layout.frame_size_bytes, 816);
    assert_eq!(layout.unwind.released_bytes, 816);

    // The same body on macOS keeps its saves above the locals.
    let darwin =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let darwin_layout = frame_with_saves(
        &darwin,
        FrameAbiPreservationConvention::DarwinAapcs64,
        true,
        false,
        &[],
        &locals,
        8,
        vec![CalleeSaveFrameSlot {
            storage_view: darwin.physical().model().view_named("x19").unwrap().id,
            ..save
        }],
    )
    .unwrap();
    assert_eq!(darwin_layout.local_storage_slots[0].frame_offset_bytes, 0);
    assert_eq!(darwin_layout.callee_save_slots[0].frame_offset_bytes, 800);
    assert_eq!(darwin_layout.frame_size_bytes, 816);
}

#[test]
fn allocated_link_register_write_gets_a_leaf_frame_slot() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let link = environment.physical().model().view_named("x30").unwrap().id;
        let abi = register_environment::selected_abi_preservation(&environment)
            .unwrap()
            .kind;
        let layout = frame(&environment, abi, CaseShape::Link, (&[], &[])).unwrap();
        assert!(!layout.contains_call);
        assert_eq!(layout.frame_size_bytes, 16);
        assert_eq!(
            layout.return_address,
            ReturnAddressFrameCustody::SavedLinkRegister {
                view: link,
                frame_offset_bytes: 0,
                size_bytes: 8,
            }
        );
    }
}

#[test]
fn aligned_local_padding_is_consumed_once_and_skips_overlays() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_x64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_x64(),
        NativeTarget::windows_arm64(),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let abi = register_environment::selected_abi_preservation(&environment)
            .unwrap()
            .kind;
        let mut slots = [0, 1, 2, 3, 4].map(spill);
        slots[1].alignment = 16;
        slots[1].byte_size = 16;
        let layout = function_layout(
            resolve_target_frame_constants(&environment, abi).unwrap(),
            TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
            semantic_vocabulary::MachineId::new(1).unwrap(),
            None,
            false,
            false,
            &[],
            &slots,
            &[
                machine_code::frame_demands::NO_LOCAL_OVERLAY,
                machine_code::frame_demands::NO_LOCAL_OVERLAY,
                4,
                machine_code::frame_demands::NO_LOCAL_OVERLAY,
                machine_code::frame_demands::NO_LOCAL_OVERLAY,
            ],
            Vec::new(),
            0,
            Vec::new(),
        )
        .unwrap();
        let offsets: Vec<_> = layout
            .local_storage_slots
            .iter()
            .map(|slot| slot.frame_offset_bytes)
            .collect();
        assert_eq!(offsets, [0, 16, 32, 8, 32], "{target:?}");
    }
}

#[test]
fn small_locals_share_padding_but_respect_alignment_and_reserved_size() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let abi = FrameAbiPreservationConvention::SystemVAMD64;
    let mut slots = [0, 1, 2, 3, 4, 5].map(spill);
    slots[1].byte_size = 16;
    slots[1].alignment = 16;
    // The gap is [8,16). Four bytes at offset 12 would be misaligned.
    slots[2].byte_size = 4;
    for slot in &mut slots[3..] {
        slot.byte_size = 4;
        slot.alignment = 4;
    }
    let layout = frame(&environment, abi, CaseShape::Bare, (&[], &slots)).unwrap();
    let offsets: Vec<_> = layout
        .local_storage_slots
        .iter()
        .map(|slot| slot.frame_offset_bytes)
        .collect();
    assert_eq!(offsets, [0, 16, 32, 12, 8, 36]);
    assert_eq!(layout.frame_size_bytes, 40);
}

#[test]
fn arm64_disjoint_arrays_use_one_reservation() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let abi = register_environment::selected_abi_preservation(&environment)
        .unwrap()
        .kind;
    let locals = [1, 2].map(
        |slot_number| selected_instructions::SelectedLocalStorageSlot {
            id: selected_instructions::LocalStorageSlotId::Structural {
                operation: semantic_vocabulary::OperationId::new(slot_number).unwrap(),
                place: semantic_vocabulary::PlaceId::new(slot_number).unwrap(),
            },
            byte_size: 384,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(
                selected_instructions::LocalStorageSlotId::Structural {
                    operation: semantic_vocabulary::OperationId::new(slot_number).unwrap(),
                    place: semantic_vocabulary::PlaceId::new(slot_number).unwrap(),
                },
            ),
        },
    );
    let layout = |overlays: &[u32]| {
        function_layout(
            resolve_target_frame_constants(&environment, abi).unwrap(),
            TargetFrameLayoutPolicy::CanonicalOrdinaryCallFrameV1,
            semantic_vocabulary::MachineId::new(1).unwrap(),
            None,
            false,
            false,
            &[],
            &locals,
            overlays,
            Vec::new(),
            0,
            Vec::new(),
        )
        .unwrap()
    };
    let private = layout(&[]);
    let shared = layout(&[1, machine_code::frame_demands::NO_LOCAL_OVERLAY]);
    assert_eq!(private.frame_size_bytes, 768);
    assert_eq!(shared.frame_size_bytes, 384);
    assert_eq!(
        shared.local_storage_slots[0].frame_offset_bytes,
        shared.local_storage_slots[1].frame_offset_bytes
    );
}

#[test]
fn x86_64_top_aligns_callee_saved_gprs_across_parities_and_keeps_win64_xmm_aligned() {
    for (target, abi, gpr_names) in [
        (
            NativeTarget::linux_x64(),
            FrameAbiPreservationConvention::SystemVAMD64,
            &["rbx", "rbp", "r12", "r13"][..],
        ),
        (
            NativeTarget::windows_x64(),
            FrameAbiPreservationConvention::MicrosoftX64,
            &["rbx", "rsi", "rdi", "rbp"][..],
        ),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let model = environment.physical().model();
        for local_count in [0_usize, 1, 2] {
            let locals: Vec<_> = (0..local_count as u32).map(spill).collect();
            for save_count in 1..=gpr_names.len() {
                let saves: Vec<_> = gpr_names[..save_count]
                    .iter()
                    .enumerate()
                    .map(|(index, name)| CalleeSaveFrameSlot {
                        abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(index as u16),
                        storage_view: model.view_named(name).unwrap().id,
                        frame_offset_bytes: (index as u64) * 8,
                        size_bytes: 8,
                        alignment_bytes: 8,
                    })
                    .collect();
                let area = (save_count as u64) * 8;
                let layout =
                    frame_with_saves(&environment, abi, true, false, &[], &locals, area, saves)
                        .unwrap();
                assert_eq!(layout.frame_size_bytes % 16, 8);
                let top_start = layout.frame_size_bytes - area;
                for (index, slot) in layout.callee_save_slots.iter().enumerate() {
                    assert_eq!(
                        slot.frame_offset_bytes,
                        top_start + (index as u64) * 8,
                        "{target:?} locals={local_count} saves={save_count} slot={index}"
                    );
                }
            }
        }
    }

    // Windows x64 with a 16-byte-aligned XMM callee-save keeps 16-byte alignment.
    let win64 =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let model = win64.physical().model();
    let saves = vec![
        CalleeSaveFrameSlot {
            abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(0),
            storage_view: model.view_named("rbx").unwrap().id,
            frame_offset_bytes: 0,
            size_bytes: 8,
            alignment_bytes: 8,
        },
        CalleeSaveFrameSlot {
            abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(1),
            storage_view: model.view_named("xmm6").unwrap().id,
            frame_offset_bytes: 16,
            size_bytes: 16,
            alignment_bytes: 16,
        },
    ];
    let layout = frame_with_saves(
        &win64,
        FrameAbiPreservationConvention::MicrosoftX64,
        true,
        false,
        &[],
        &[],
        32,
        saves,
    )
    .unwrap();
    assert_eq!(layout.frame_size_bytes, 72);
    assert_eq!(layout.callee_save_slots[0].frame_offset_bytes, 32);
    assert_eq!(layout.callee_save_slots[1].frame_offset_bytes, 48);
    assert_eq!(layout.callee_save_slots[1].frame_offset_bytes % 16, 0);
}

#[test]
fn allocation_binds_spill_escapes_and_scan_homes_to_the_final_rows() {
    use post_allocation_machine::{
        MachineRowsBuilder, NewMachineInstruction, PhysicalAddressOperation,
        PhysicalOperandFootprint,
    };
    use register_model::{RegisterOperandAccess, RegisterUnitList};
    use selected_instructions::{
        FrameSlotAccess, FrameSlotAccessKind, FrameStorageSlotId, LocalStorageSlotId,
        MachineAlternative, MachineAlternativeApplicability, MachineAlternativeFamily as Family,
        MachineAlternativeKey, MachineEncodedEffects, MachineLatencyKnowledge,
        MachineSizeKnowledge, SelectedBlockId, SelectedFunction, SelectedFunctionContracts,
        SelectedInstructionId, StackSlotReason, VirtualRegisterId,
    };
    use std::sync::Arc;

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let mut slots = [0, 1, 2, 3].map(spill);
    let operation = semantic_vocabulary::OperationId::new(1).unwrap();
    slots[2].id = LocalStorageSlotId::StructuralCallArgument {
        operation,
        argument_index: 0,
    };
    slots[2].reason = StackSlotReason::NonInlinedAbiCall(operation);
    let place = semantic_vocabulary::PlaceId::new(1).unwrap();
    slots[3].id = LocalStorageSlotId::Structural { operation, place };
    slots[3].reason = StackSlotReason::EscapedAddress(place);
    let mut layout = frame(
        &environment,
        FrameAbiPreservationConvention::SystemVAMD64,
        CaseShape::Call,
        (&[], &slots),
    )
    .unwrap();
    let alternative = |family| {
        Arc::new(MachineAlternative {
            key: MachineAlternativeKey { family, variant: 0 },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(4),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![]),
        })
    };
    let block = SelectedBlockId(1);
    let selected = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: layout.machine,
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: slots.to_vec(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: block,
        blocks: Default::default(),
    };
    let mut rows = MachineRowsBuilder::with_capacity(1, 1, 3);
    rows.begin_function(layout.machine, &slots, &[]).unwrap();
    rows.begin_block(block).unwrap();
    let frame_address = alternative(Family::FrameAddress);
    let address = |index, slot| NewMachineInstruction {
        instruction: SelectedInstructionId(index),
        alternative: &frame_address,
        address: Some(PhysicalAddressOperation::Frame(FrameSlotAccess {
            slot,
            byte_offset: 0,
            access: FrameSlotAccessKind::Address,
        })),
        units: Default::default(),
    };
    rows.push_instruction(address(0, FrameStorageSlotId::Local(slots[0].id)))
        .unwrap();
    let home = environment.physical().model().view_named("rax").unwrap();
    let register = VirtualRegisterId(17);
    let instruction = SelectedInstructionId(1);
    let family = Family::LeadingZerosU64;
    rows.push_operand(PhysicalOperandFootprint {
        operand: 0,
        virtual_register: register,
        class: home.class,
        view: home.id,
        access: RegisterOperandAccess::Use,
        storage_units: RegisterUnitList::from_slice(&home.units),
        read_units: RegisterUnitList::from_slice(&home.units),
        write_units: RegisterUnitList::EMPTY,
        write_semantics: None,
    });
    rows.push_instruction(NewMachineInstruction {
        instruction,
        alternative: &alternative(family),
        address: None,
        units: Default::default(),
    })
    .unwrap();
    super::bind_allocated_facts(
        &mut layout,
        &selected,
        rows.current_function(),
        &environment,
    )
    .unwrap();
    let facts = &layout.allocated_facts;
    assert_eq!(facts.private_slots(), &[false, true, false, false]);
    assert_eq!(
        facts.bit_scan_source(block, instruction, family),
        Some((register, home.id))
    );
    assert_eq!(
        facts.bit_scan_source(SelectedBlockId(0), instruction, family),
        None
    );
    assert_eq!(
        facts.bit_scan_source(block, instruction, Family::LeadingZerosU32),
        None
    );
    let scan = (instruction, block, family, register, home.id);
    let mut reconstructed = post_allocation_machine::test_support::placeholder_plan();
    let plan = Arc::make_mut(&mut reconstructed);
    Arc::make_mut(&mut plan.selected).functions = vec![selected.clone()].into();
    plan.rows = rows.finish();
    let verify = |layout: &mut machine_code::FunctionTargetFrameLayout| {
        super::verify_allocated_facts(std::slice::from_mut(layout), plan, &environment)
    };
    verify(&mut layout).unwrap();
    layout.set_allocated_facts(Box::new([true, true, false, false]), Box::new([scan]));
    assert_eq!(
        verify(&mut layout),
        Err(TargetFrameLayoutError::NonCanonicalLayout)
    );
    let mut stale = scan;
    stale.3 = VirtualRegisterId(18);
    layout.set_allocated_facts(Box::new([false, true, false, false]), Box::new([stale]));
    assert_eq!(
        verify(&mut layout),
        Err(TargetFrameLayoutError::NonCanonicalLayout)
    );
    for unknown in [
        FrameStorageSlotId::ActivationBase,
        FrameStorageSlotId::Local(spill(99).id),
    ] {
        let mut rows = MachineRowsBuilder::with_capacity(1, 1, 1);
        rows.begin_function(layout.machine, &slots, &[]).unwrap();
        rows.begin_block(block).unwrap();
        rows.push_instruction(address(2, unknown)).unwrap();
        super::bind_allocated_facts(
            &mut layout,
            &selected,
            rows.current_function(),
            &environment,
        )
        .unwrap();
        assert_eq!(layout.allocated_facts.private_slots(), &[false; 4]);
    }
    layout.set_allocated_facts(Box::new([true; 4]), Box::new([scan, scan]));
    assert_eq!(
        layout
            .allocated_facts
            .bit_scan_source(block, instruction, family),
        None
    );
}

fn spill(register: u32) -> selected_instructions::SelectedLocalStorageSlot {
    let slot = selected_instructions::LocalStorageSlotId::Spill {
        register: selected_instructions::VirtualRegisterId(register),
    };
    selected_instructions::SelectedLocalStorageSlot {
        id: slot,
        byte_size: 8,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
    }
}

#[test]
fn riscv_frame_keeps_the_link_chain_at_the_top_of_an_aligned_frame() {
    let frame =
        super::plan_riscv64_frame_extended(&[(8, 8), (8, 8)], 1, &[27, 9, 27], &[]).unwrap();
    assert_eq!(frame.size_bytes, 64);
    assert_eq!(frame.local_offsets, [0, 8]);
    assert_eq!(frame.spill_offsets, [16]);
    assert_eq!(
        frame.saved_int_registers,
        [(9, 24), (27, 32), (8, 48), (1, 56)]
    );
    assert!(frame.saved_float_registers.is_empty());
    let empty = super::plan_riscv64_frame_extended(&[], 0, &[], &[]).unwrap();
    assert_eq!(empty.size_bytes, 16);
    assert_eq!(empty.saved_int_registers, [(8, 0), (1, 8)]);
    for register in [0, 1, 2, 3, 4, 5, 10, 17, 28, 31, 32] {
        assert!(super::plan_riscv64_frame_extended(&[], 0, &[register], &[]).is_err());
    }
    assert!(super::plan_riscv64_frame_extended(&[], usize::MAX, &[], &[]).is_err());
    // The local alone fits. The frame record must also be checked before
    // attempting to allocate an oversized 2 GiB frame.
    assert!(super::plan_riscv64_frame_extended(&[(MAX_FRAME_BYTES - 8, 8)], 0, &[], &[]).is_err());
}

#[test]
fn riscv_extended_frame_packs_aligned_locals_and_float_saves() {
    let frame = super::plan_riscv64_frame_extended(
        &[(1, 1), (16, 16), (4, 4)],
        1,
        &[27, 8, 9, 27],
        &[27, 8, 27],
    )
    .unwrap();
    assert_eq!(frame.size_bytes, 96);
    assert_eq!(frame.local_offsets, [0, 16, 32]);
    assert_eq!(frame.spill_offsets, [40]);
    assert_eq!(
        frame.saved_int_registers,
        [(9, 48), (27, 56), (8, 80), (1, 88)]
    );
    assert_eq!(frame.saved_float_registers, [(8, 64), (27, 72)]);

    let empty = super::plan_riscv64_frame_extended(&[], 0, &[], &[]).unwrap();
    assert_eq!(empty.size_bytes, 16);
    assert!(empty.local_offsets.is_empty());
    assert!(empty.spill_offsets.is_empty());
    assert_eq!(empty.saved_int_registers, [(8, 0), (1, 8)]);
    assert!(empty.saved_float_registers.is_empty());

    assert!(super::plan_riscv64_frame_extended(&[], 0, &[10], &[]).is_err());
    assert!(super::plan_riscv64_frame_extended(&[], 0, &[], &[10]).is_err());
    assert!(super::plan_riscv64_frame_extended(&[(8, 3)], 0, &[], &[]).is_err());
}

#[test]
fn scalar_frame_packs_words_and_saves_each_modified_register_once() {
    let frame = super::plan_scalar_frame(2, 1, &[31, 24, 31]).unwrap();
    assert_eq!(frame.local_offset(0), Some(0));
    assert_eq!(frame.local_offset(1), Some(8));
    assert_eq!(frame.local_offset(2), None);
    assert_eq!(frame.spill_offset(0), Some(16));
    assert_eq!(frame.spill_offset(1), None);
    assert_eq!(frame.saved_registers, [(24, 24), (31, 32)]);
    assert_eq!(frame.size_bytes, 48);
    assert_eq!(super::plan_scalar_frame(0, 0, &[]).unwrap().size_bytes, 0);
    assert_eq!(super::plan_scalar_frame(0, 1, &[]).unwrap().size_bytes, 16);
}

#[test]
fn scalar_frame_rejects_invalid_saves_and_oversized_rosters_before_allocation() {
    for register in [0, 1, 2, 16, 23, 32, 255] {
        assert!(super::plan_scalar_frame(0, 0, &[register]).is_err());
    }
    #[cfg(target_pointer_width = "64")]
    for (locals, spills) in [(usize::MAX, 0), (0, usize::MAX), (usize::MAX, usize::MAX)] {
        assert!(super::plan_scalar_frame(locals, spills, &[]).is_err());
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn alpha_word_slots_cover_the_upward_address_space_without_expanding_it() {
    let top = (1u64 << 36) - super::ScalarFrame::ALPHA_STACK_ORIGIN;
    let words = (top / 8) as usize;
    let frame = super::plan_scalar_frame(words - 2, 1, &[24]).unwrap();
    assert_eq!(frame.size_bytes, top);
    assert_eq!(frame.local_offset(words - 3), Some(top - 24));
    assert_eq!(frame.local_offset(words - 2), None);
    assert_eq!(frame.spill_offset(0), Some(top - 16));
    assert_eq!(frame.saved_registers, [(24, top - 8)]);
    assert!(super::plan_scalar_frame(words + 1, 0, &[]).is_err());
    assert!(super::plan_scalar_frame(words, 1, &[]).is_err());
    assert!(super::plan_scalar_frame(words - 1, 1, &[24]).is_err());
    assert!(super::plan_riscv64_frame_extended(&[], words, &[], &[]).is_err());
}

#[test]
fn scalar_frame_shares_word_placement_with_register_leaf_frames() {
    let scalar = super::plan_scalar_frame(2, 1, &[24]).unwrap();
    for (target, abi, register) in [
        (
            NativeTarget::linux_x64(),
            FrameAbiPreservationConvention::SystemVAMD64,
            "rbx",
        ),
        (
            NativeTarget::linux_arm64(),
            FrameAbiPreservationConvention::Aapcs64,
            "x19",
        ),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let save = CalleeSaveFrameSlot {
            abstract_slot: machine_code::NonAuthoritativeCalleeSaveSlotId(0),
            storage_view: environment
                .physical()
                .model()
                .view_named(register)
                .unwrap()
                .id,
            frame_offset_bytes: 0,
            size_bytes: 8,
            alignment_bytes: 8,
        };
        let layout = frame_with_saves(
            &environment,
            abi,
            false,
            false,
            &[],
            &[spill(0), spill(1), spill(2)],
            8,
            vec![save],
        )
        .unwrap();
        let offsets: Vec<_> = layout
            .local_storage_slots
            .iter()
            .map(|slot| slot.frame_offset_bytes)
            .collect();
        assert_eq!(offsets.len(), 3);
        assert_eq!(scalar.local_offset(0), Some(offsets[0]));
        assert_eq!(scalar.local_offset(1), Some(offsets[1]));
        assert_eq!(scalar.spill_offset(0), Some(offsets[2]));
        assert_eq!(
            layout.callee_save_slots[0].frame_offset_bytes,
            scalar.saved_registers[0].1
        );
        assert_eq!(layout.frame_size_bytes, scalar.size_bytes);
    }
}

#[test]
fn bare_leaf_has_no_prologue_or_epilogue_work() {
    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let abi = frame_unwind_policy(target).unwrap().abi;
        let leaf = frame(&environment, abi, CaseShape::Bare, (&[], &[])).unwrap();
        assert_eq!(leaf.frame_size_bytes, 0, "{target:?}");
        assert_eq!(leaf.stack_probe.touches, 0);
        assert_eq!(leaf.unwind.released_bytes, 0);
        assert!(leaf.unwind.restores.is_empty());
        let nonleaf = frame(&environment, abi, CaseShape::Call, (&[], &[])).unwrap();
        assert_ne!(nonleaf.frame_size_bytes, 0, "{target:?}");
    }
}

#[test]
fn wide_low_alignment_locals_align_to_stack_boundary_without_changing_abi_alignment() {
    use selected_instructions::{LocalStorageSlotId, SelectedLocalStorageSlot, StackSlotReason};
    use semantic_vocabulary::{OperationId, PlaceId};

    let buffer_slot_id = LocalStorageSlotId::Structural {
        operation: OperationId::new(42).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let large_buffer = SelectedLocalStorageSlot {
        id: buffer_slot_id,
        byte_size: 65_600,
        alignment: 4,
        reason: StackSlotReason::for_test_slot(buffer_slot_id),
    };
    let slots = [spill(0), spill(1), spill(2), large_buffer.clone(), spill(3)];

    for target in [
        NativeTarget::linux_x64(),
        NativeTarget::macos_x64(),
        NativeTarget::windows_x64(),
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let abi = frame_unwind_policy(target).unwrap().abi;
        // Windows ARM64 places the 8-byte saved link register below locals, so locals
        // begin at offset 8; two 8-byte spills reach offset 24 (mod 16 == 8) there,
        // while three 8-byte spills reach base + 24 (mod 16 == 8) on the other targets.
        let target_slots = if target == NativeTarget::windows_arm64() {
            vec![spill(0), spill(1), large_buffer.clone(), spill(2)]
        } else {
            slots.to_vec()
        };
        let buffer_index = target_slots.len() - 2;
        let trailing_spill_index = target_slots.len() - 1;
        let layout = frame(&environment, abi, CaseShape::Call, (&[], &target_slots)).unwrap();
        assert!(
            layout
                .local_storage_slots
                .windows(2)
                .all(|pair| pair[0].id < pair[1].id)
        );
        let unaligned_extent = layout
            .local_storage_slot(target_slots[buffer_index - 1].id)
            .unwrap()
            .frame_offset_bytes
            + 8;
        assert_eq!(unaligned_extent % 16, 8, "{target:?}");

        // The 65,600-byte 4-aligned aggregate promotes from `unaligned_extent` (mod 16 == 8)
        // to 16-byte placement at `unaligned_extent + 8`, preserves its ABI alignment (4),
        // and lets the trailing 8-byte spill reuse the `[unaligned_extent, unaligned_extent + 8)` gap.
        let placed_buffer = layout.local_storage_slot(buffer_slot_id).unwrap();
        assert_eq!(
            placed_buffer.frame_offset_bytes,
            unaligned_extent + 8,
            "{target:?}"
        );
        assert_eq!(placed_buffer.frame_offset_bytes % 16, 0, "{target:?}");
        assert_eq!(placed_buffer.alignment_bytes, 4, "{target:?}");
        assert_eq!(placed_buffer.reserved_size_bytes(16), 65_600, "{target:?}");
        assert_eq!(
            layout
                .local_storage_slot(target_slots[trailing_spill_index].id)
                .unwrap()
                .frame_offset_bytes,
            unaligned_extent,
            "{target:?}"
        );
    }

    // A leaf x86-64 function with a >= 16-byte, 1-byte-aligned local must still
    // align its activation frame to the ABI entry residue (8 mod 16) so post-prologue
    // RSP is 16-byte aligned for the wide stack slot.
    let byte_array_id = LocalStorageSlotId::Structural {
        operation: OperationId::new(43).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let byte_array = SelectedLocalStorageSlot {
        id: byte_array_id,
        byte_size: 32,
        alignment: 1,
        reason: StackSlotReason::for_test_slot(byte_array_id),
    };
    let sysv =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let leaf_layout = frame(
        &sysv,
        FrameAbiPreservationConvention::SystemVAMD64,
        CaseShape::Bare,
        (&[], &[byte_array]),
    )
    .unwrap();
    assert_eq!(leaf_layout.local_storage_slots[0].frame_offset_bytes, 0);
    assert_eq!(leaf_layout.local_storage_slots[0].alignment_bytes, 1);
    assert_eq!(leaf_layout.frame_size_bytes % 16, 8);
    assert_eq!(leaf_layout.frame_size_bytes, 40);
}
