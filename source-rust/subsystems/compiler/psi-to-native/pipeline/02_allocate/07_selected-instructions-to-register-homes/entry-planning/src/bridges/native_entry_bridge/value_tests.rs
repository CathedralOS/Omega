use super::*;
use crate::bridge_values::value_pieces;
use calling_conventions::{CallSignature, CallingPolicy, ValueLocation, evaluate_call_plan};
#[test]
fn darwin_record_uses_its_inbound_stack_slot_and_internal_scalar_slot() {
    let policy = CallingPolicy::native_for_target(NativeTarget::macos_arm64());
    let mut parameters = vec![ValueShape::integer(8, 8); 8];
    parameters.extend([
        ValueShape::integer(1, 1),
        ValueShape::integer(4, 2),
        ValueShape::integer(1, 1),
    ]);
    let internal = evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: parameters.clone(),
            result: None,
        },
    )
    .unwrap();
    parameters[9] = ValueShape::integer_aggregate(4, 2);
    let inbound = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        policy,
        &CallSignature {
            parameters,
            result: None,
        },
    )
    .unwrap();
    let transport = value_transport(
        &inbound.plan().call.parameters[9],
        &internal.parameters[9],
        0,
    )
    .unwrap();
    assert_eq!(transport.byte_size, 4);
    assert!(matches!(
        transport.source.pieces()[0].location,
        WordLocation::Stack(8)
    ));
    assert!(matches!(
        transport.destination.pieces()[0].location,
        WordLocation::Stack(2)
    ));
}

#[test]
fn stack_aggregate_is_partitioned_without_widening_its_tail() {
    let placement = ValuePlacement {
        shape: ValueShape::integer(13, 1),
        locations: vec![ValueLocation::Stack {
            stack_byte_offset: 32,
            value_byte_offset: 0,
            byte_size: 13,
            alignment: 1,
        }],
    };
    let pieces = value_pieces(&placement, 13).unwrap();
    assert_eq!(
        pieces
            .iter()
            .map(|piece| (piece.value_byte_offset, piece.byte_size))
            .collect::<Vec<_>>(),
        vec![(0, 8), (8, 4), (12, 1)]
    );
}
#[test]
fn missing_or_overlapping_member_does_not_cover_the_value_extent() {
    let mut placement = evaluate_call_plan(
        CallingPolicy::Aapcs64,
        &CallSignature {
            parameters: vec![ValueShape::homogeneous_float_aggregate(8, 2)],
            result: None,
        },
    )
    .unwrap()
    .parameters
    .remove(0);
    placement.locations.pop();
    assert!(matches!(
        value_pieces(&placement, 16).map_err(Error::from),
        Err(Error::UnsupportedValueTransport)
    ));
    placement.locations.push(placement.locations[0]);
    assert!(matches!(
        value_pieces(&placement, 16).map_err(Error::from),
        Err(Error::UnsupportedValueTransport)
    ));
}

#[test]
fn installed_interrupt_entry_bridge_populates_21_word_arrival_frame_and_preserves_ist_root() {
    use arena::Arena;
    use calling_conventions::{
        EntryControl, EntryStack, MachineRegime, MachineState, MachineStateSet, Preemption,
        RegisterSet, StateFootprintEvidence, StatePlan, ValueShape,
        evaluate_ordinary_boundary_entry_plan,
    };

    let make_request = || {
        let target = NativeTarget::linux_x64();
        let policy = CallingPolicy::native_for_target(target);
        let ack_shape =
            ValueShape::integer(ack::BYTES, runtime_abi::static_interrupts::ALIGNMENT as u16);
        let signature = CallSignature {
            parameters: vec![ack_shape],
            result: None,
        };
        let internal = evaluate_call_plan(policy, &signature).unwrap();
        let mut inbound = evaluate_ordinary_boundary_entry_plan(policy, &signature)
            .unwrap()
            .plan()
            .clone();
        inbound.call.entry_control = EntryControl::InterruptReturn;
        let preserved = MachineStateSet::new([
            MachineState::GeneralRegisters,
            MachineState::Flags,
            MachineState::InstructionPointer,
            MachineState::StackPointer,
        ]);
        inbound.state = StatePlan {
            initial_regime: MachineRegime::X86Long64,
            interrupted_state: preserved
                .union(MachineStateSet::new([MachineState::VectorRegisters])),
            saved_state: preserved,
            restored_state: preserved,
            permitted_transitive_use: preserved
                .union(MachineStateSet::new([MachineState::SegmentState])),
            stack: EntryStack::Dedicated { class: 1 },
            preemption: Preemption::Masked,
        };
        let mut parameters = Arena::with_capacity(1);
        parameters.insert(recipes::NativeEntryParameter {
            inbound_ordinal: 0,
            scalar_codec: 0,
        });
        NativeEntryBridgeRequest {
            target,
            internal,
            inbound,
            body_footprint: Some(
                StateFootprintEvidence::new(
                    RegisterSet::new([
                        MachineRegister::X86Rax,
                        MachineRegister::X86Rdx,
                        MachineRegister::X86Rsp,
                    ]),
                    MachineStateSet::new([
                        MachineState::Flags,
                        MachineState::InstructionPointer,
                        MachineState::StackPointer,
                    ]),
                )
                .into(),
            ),
            parameters,
        }
    };

    for frame in [
        InstalledInterruptFrame::NoErrorCode,
        InstalledInterruptFrame::ErrorCode,
    ] {
        let entry_plan = InstalledInterruptEntryPlan::new(frame);
        let bridge = plan_installed_interrupt_entry_bridge(make_request(), entry_plan)
            .expect("installed interrupt entry bridge must plan");
        let ops = &bridge.instructions().operations;
        let local_bytes = ops
            .iter()
            .find_map(|op| match op {
                Op::Frame {
                    bytes, enter: true, ..
                } => Some(*bytes),
                _ => None,
            })
            .expect("bridge must allocate local frame");
        assert!(
            local_bytes >= 21 * 8 + ack::BYTES + 8,
            "local frame ({local_bytes}) must hold snapshot, saved_root, and 21-word arrival_frame"
        );
        let root_offset = local_bytes + entry_plan.saved_register_bytes;

        // Locate the FrameAddress + PointerMemory store to root::ARRIVAL_FRAME.
        let mut arrival_frame_offset = None;
        for window in ops.windows(2) {
            if let [
                Op::FrameAddress {
                    register: addr_reg,
                    offset,
                },
                Op::PointerMemory {
                    register: store_reg,
                    offset: root::ARRIVAL_FRAME,
                    size: 8,
                    load: false,
                    ..
                },
            ] = window
                && addr_reg == store_reg
            {
                arrival_frame_offset = Some(*offset);
            }
        }
        let arrival_frame = arrival_frame_offset.expect(
            "bridge must compute arrival_frame address and store it to root::ARRIVAL_FRAME",
        );

        // Collect all 8-byte FrameMemory load->store copies into `arrival_frame[0..21]`.
        let mut copied_sources = std::collections::BTreeMap::new();
        let mut const_stores = std::collections::BTreeMap::new();
        for window in ops.windows(2) {
            match window {
                [
                    Op::FrameMemory {
                        register: r1,
                        offset: src,
                        size: 8,
                        load: true,
                        ..
                    },
                    Op::FrameMemory {
                        register: r2,
                        offset: dst,
                        size: 8,
                        load: false,
                        ..
                    },
                ] if r1 == r2
                    && *dst >= arrival_frame
                    && *dst < arrival_frame + 21 * 8
                    && (*dst - arrival_frame) % 8 == 0 =>
                {
                    let index = (*dst - arrival_frame) / 8;
                    copied_sources.insert(index, *src);
                }
                [
                    Op::Constant {
                        register: r1,
                        value,
                    },
                    Op::FrameMemory {
                        register: r2,
                        offset: dst,
                        size: 8,
                        load: false,
                        ..
                    },
                ] if r1 == r2
                    && *dst >= arrival_frame
                    && *dst < arrival_frame + 21 * 8
                    && (*dst - arrival_frame) % 8 == 0 =>
                {
                    let index = (*dst - arrival_frame) / 8;
                    const_stores.insert(index, *value);
                }
                _ => {}
            }
        }

        // Verify GPR order [rax, rbx, rcx, rdx, rsi, rdi, rbp, r8..r15] in slots 0..15.
        for (frame_index, hw_reg) in ARRIVAL_FRAME_GPRS.into_iter().enumerate() {
            let push_index = SAVED_GPRS.iter().position(|&r| r == hw_reg).unwrap();
            let expected_src = local_bytes + ((SAVED_GPRS.len() - 1 - push_index) as u32) * 8;
            assert_eq!(
                copied_sources.get(&(frame_index as u32)).copied(),
                Some(expected_src),
                "GPR slot {frame_index} (hw reg {hw_reg}) mismatch for {frame:?}"
            );
        }

        // Verify slot 15 (`error_code`): 0 for NoErrorCode, root_offset + 8 for ErrorCode.
        match frame {
            InstalledInterruptFrame::NoErrorCode => {
                assert_eq!(const_stores.get(&15).copied(), Some(0));
                assert!(!copied_sources.contains_key(&15));
            }
            InstalledInterruptFrame::ErrorCode => {
                assert_eq!(copied_sources.get(&15).copied(), Some(root_offset + 8));
                assert!(!const_stores.contains_key(&15));
            }
            InstalledInterruptFrame::OpaqueFatal => unreachable!(),
        }

        // Verify slots 16..21 (`rip, cs, rflags, rsp, ss`) copied from root_offset + 16..56.
        for word_index in 0..5_u32 {
            assert_eq!(
                copied_sources.get(&(16 + word_index)).copied(),
                Some(root_offset + 16 + word_index * 8),
                "hardware return word {word_index} mismatch for {frame:?}"
            );
        }

        // Verify `[IST_TOP - 56]` (`root_offset`) is never leaked into `arrival_frame`
        // and never overwritten.
        assert!(
            !copied_sources.values().any(|&src| src == root_offset),
            "root_ptr at [IST_TOP - 56] must never be copied into arrival_frame"
        );
        assert!(
            !ops.iter().any(|op| matches!(
                op,
                Op::FrameMemory {
                    offset,
                    load: false,
                    ..
                } if *offset == root_offset
            )),
            "root_ptr slot at [IST_TOP - 56] must never be overwritten"
        );
    }
}
