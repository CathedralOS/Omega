//! Exercise the pre-allocation candidate with direct, constant-offset frame accesses.

use super::*;
use crate::selected_rewrites::test_support::caller_and_callee;
use operation_evidence::value_ranges::ValueRange;
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::{
    machine_effects::machine_semantic_kind, rewriting::instruction,
};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionId, SelectedInstructionKind as Kind,
    SelectedLocalStorageSlot, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedProgram, SelectedValueRanges, StackSlotReason,
    VirtualRegisterId, VirtualRegisterOrigin, instructions::SseIntegerOp,
    terminator_instruction_mut,
};
use semantic_vocabulary::{IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, ValueId};
use std::sync::Arc;
use target::{NativeTarget, X86FeatureSet, X86TargetFeature};

pub(super) const LOAD: SelectedInstructionId = SelectedInstructionId(0);

pub(super) fn frame_accesses(
    environment: &ValidatedTargetRegisterEnvironment,
    stores: &[(u32, u32)],
    load: (u32, u32),
    signed: bool,
) -> SelectedFunction {
    let mut function = caller_and_callee(environment).caller;
    let operation = OperationId::new(10).unwrap();
    let place = PlaceId::new(1).unwrap();
    let local = LocalStorageSlotId::Structural { operation, place };
    function.local_storage_slots.push(SelectedLocalStorageSlot {
        id: local,
        byte_size: 32,
        alignment: 8,
        reason: StackSlotReason::NonRegisterAggregate(place),
    });
    function.calls.clear();
    function.blocks[0].instructions.clear();
    let template = function.virtual_registers[1].clone();
    function.virtual_registers.clear();
    let slot = FrameStorageSlotId::Local(local);
    let constraint = |kind| {
        let key = environment
            .selected_keys_ref()
            .for_semantic(machine_semantic_kind(kind))
            .unwrap();
        environment.constraint(key).unwrap()
    };
    let mut scratch = Vec::new();
    let first_scratch = stores.len() + 1 + usize::from(signed || load.1 == 16);
    for (index, (byte_offset, byte_count)) in stores.iter().copied().chain([load]).enumerate() {
        let read = index == stores.len();
        let kind = match (read, byte_count) {
            (false, 1) => Kind::Store8Frame {
                slot: slot.into(),
                byte_offset,
            },
            (false, 2) => Kind::Store16Frame {
                slot: slot.into(),
                byte_offset,
            },
            (false, 4) => Kind::Store32Frame {
                slot: slot.into(),
                byte_offset,
            },
            (false, 8) => Kind::Store64 {
                slot: slot.into(),
                byte_offset,
            },
            (true, 1) => Kind::Load8Frame {
                slot: slot.into(),
                byte_offset,
            },
            (true, 2) => Kind::Load16Frame {
                slot: slot.into(),
                byte_offset,
            },
            (true, 4) => Kind::Load32Frame {
                slot: slot.into(),
                byte_offset,
            },
            (true, 8) => Kind::Load64Frame {
                slot: slot.into(),
                byte_offset,
            },
            (true, 16) => Kind::PackedLoad128Frame {
                slot: slot.into(),
                byte_offset,
            },
            _ => panic!("invalid width"),
        };
        // The two original terminators own instruction IDs 1 and 2.
        let id = if read {
            LOAD
        } else {
            SelectedInstructionId(index as u32 + 3)
        };
        let source_value = ValueId::new(index as u64 + 1).unwrap();
        let mut register = template.clone();
        register.id = VirtualRegisterId(index as u32);
        register.origin = if byte_count == 16 {
            register.class = constraint(kind).operands[0].class;
            register.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
            VirtualRegisterOrigin::InstructionScratch {
                instruction: id,
                operand: 0,
            }
        } else if read {
            VirtualRegisterOrigin::InstructionResult {
                instruction: id,
                source_value,
            }
        } else {
            VirtualRegisterOrigin::EntryParameter {
                parameter_index: index,
                source_value,
            }
        };
        let row = constraint(kind);
        let mut access = if row.operands.len() == 2 {
            let mut address = template.clone();
            address.id = VirtualRegisterId((first_scratch + scratch.len()) as u32);
            address.origin = VirtualRegisterOrigin::InstructionScratch {
                instruction: id,
                operand: 1,
            };
            let access = instruction(id, kind, row, &[register.id, address.id]);
            scratch.push(address);
            access
        } else {
            instruction(id, kind, row, &[register.id])
        };
        access.provenance.extend_operations([operation]);
        function.blocks[0].instructions.push(access);
        function.virtual_registers.push(register);
        function.memory_accesses.push(SelectedMemoryAccess {
            instruction: id,
            role: if read {
                SelectedMemoryAccessRole::ReadLocal { slot: local }
            } else {
                SelectedMemoryAccessRole::WriteLocal { slot: local }
            },
            origin: SelectedMemoryAccessOrigin::Operation(operation),
            place,
            byte_offset,
            byte_count,
        });
    }
    let mut output = VirtualRegisterId(stores.len() as u32);
    if signed || load.1 == 16 {
        let kind = match load.1 {
            1 => Kind::SignExtendI8,
            2 => Kind::SignExtendI16,
            4 => Kind::SignExtendI32,
            16 => Kind::PackedToGpr64,
            _ => panic!("invalid load width"),
        };
        let id = SelectedInstructionId(stores.len() as u32 + 3);
        let mut register = template;
        register.id = VirtualRegisterId(output.0 + 1);
        register.origin = VirtualRegisterOrigin::InstructionResult {
            instruction: id,
            source_value: ValueId::new(u64::from(register.id.0) + 1).unwrap(),
        };
        function.blocks[0].instructions.push(instruction(
            id,
            kind,
            constraint(kind),
            &[output, register.id],
        ));
        output = register.id;
        function.virtual_registers.push(register);
    }
    function.virtual_registers.extend(scratch);
    terminator_instruction_mut(&mut function.blocks[1].terminator).operands[0].virtual_register =
        output;
    function
}

pub(super) fn forward(
    environment: &ValidatedTargetRegisterEnvironment,
    function: SelectedFunction,
) -> Option<SelectedFunction> {
    forward_with_features(environment, function, X86FeatureSet::EMPTY)
}

fn forward_with_features(
    environment: &ValidatedTargetRegisterEnvironment,
    function: SelectedFunction,
    features: X86FeatureSet,
) -> Option<SelectedFunction> {
    let position = function.blocks[0]
        .instructions
        .iter()
        .position(|row| row.id == LOAD)
        .unwrap();
    let load = &function.blocks[0].instructions[position];
    assert!(is_load_candidate(load.kind));
    let output = load
        .operands
        .iter()
        .find(|operand| operand.access == RegisterOperandAccess::Def)
        .unwrap()
        .virtual_register;
    let mut remaining = function.memory_accesses.clone();
    let read = remaining
        .iter()
        .position(|access| access.instruction == LOAD)
        .unwrap();
    let width = remaining.remove(read).byte_count * 8;
    // The packed value has no integer interval. Preserve the input facts as well.
    let mut facts = vec![(
        VirtualRegisterId(0),
        ValueRange::new(i128::from(i64::MIN), i128::from(i64::MAX)).unwrap(),
    )];
    if width <= 64 {
        facts.push((output, ValueRange::new(0, (1i128 << width) - 1).unwrap()));
    }
    let ranges = SelectedValueRanges {
        register_ranges: Arc::from(facts.clone()),
        block_offsets: Arc::from([0, 0, facts.len() as u32]),
        block_entries: Arc::from(facts),
    };
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = environment.target();
    plan.entry = function.machine;
    plan.contracts = Arc::new(
        crate::machine_fixture::native_contracts(plan.target, plan.entry)
            .with_x86_deployment_features(features)
            .with_selected_value_ranges(vec![(plan.entry, Arc::new(ranges.clone()))]),
    );
    plan.functions = vec![function].into();
    let program = SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([1; 32]),
    };
    let attempt = stored_load_forwarding_candidate(
        SelectedProgramRef::new(&program),
        CandidateSite {
            function_index: 0,
            block_index: 0,
            position: CandidatePosition::Body(position),
        },
        &mut PreAllocationAdmissionContext::new(
            environment,
            OptimizationWorkBudget::new(1, 1, 64_000_000, 1, 1).unwrap(),
        ),
    )
    .unwrap();
    let CandidateAttempt::Applied { transformation, .. } = attempt else {
        assert!(matches!(
            attempt,
            CandidateAttempt::Clean { declined: 1, .. }
        ));
        return None;
    };
    let rewritten = transformation.transformed();
    selected_instructions::verify_selected_plan_invariants(rewritten).unwrap();
    assert_eq!(
        rewritten.contracts.selected_value_ranges(rewritten.entry),
        Some(&ranges)
    );
    let before = &program.plan.functions[0];
    let after = &rewritten.functions[0];
    let mut measure = ProgressMeasure::default();
    let previous = measure
        .count(&program.plan, before.virtual_registers.len())
        .unwrap();
    assert!(
        measure
            .count(rewritten, after.virtual_registers.len())
            .unwrap()
            < previous
    );
    let replacement = after.blocks[0]
        .instructions
        .iter()
        .find(|row| row.id == LOAD)
        .unwrap();
    assert_eq!(
        replacement.provenance,
        before.blocks[0].instructions[position].provenance
    );
    assert_eq!(
        replacement.operands.last().unwrap().virtual_register,
        output
    );
    assert_eq!(after.memory_accesses, remaining);
    Some(after.clone())
}

// Evaluate only the register arithmetic. A surviving load fails the test.
fn evaluate(function: &SelectedFunction, inputs: &[u64]) -> u64 {
    let mut words = vec![None; function.virtual_registers.len()];
    for (register, &value) in words.iter_mut().zip(inputs) {
        *register = Some(value);
    }
    for row in &function.blocks[0].instructions[inputs.len()..] {
        let read =
            |operand: usize| words[row.operands[operand].virtual_register.0 as usize].unwrap();
        let value = match (row.kind, row.operands.len()) {
            (Kind::ZeroExtendU8, 2) => u64::from(read(0) as u8),
            (Kind::ZeroExtendU16, 2) => u64::from(read(0) as u16),
            (Kind::ZeroExtendU32, 2) => u64::from(read(0) as u32),
            (Kind::SignExtendI8, 2) => read(0) as i8 as u64,
            (Kind::SignExtendI16, 2) => read(0) as i16 as u64,
            (Kind::SignExtendI32, 2) => read(0) as i32 as u64,
            (Kind::ShiftLeftI64Immediate { shift }, 2) => read(0) << shift,
            (Kind::ShiftRightU64Immediate { shift }, 2) => read(0) >> shift,
            (Kind::BitwiseOrI64, 3) => read(0) | read(1),
            _ => panic!("unexpected replacement {:?}", row.kind),
        };
        words[row.operands.last().unwrap().virtual_register.0 as usize] = Some(value);
    }
    let result =
        terminator_instruction(&function.blocks[1].terminator).operands[0].virtual_register;
    words[result.0 as usize].unwrap()
}

#[test]
fn combines_frame_stores_by_address_and_masks_dirty_upper_bits() {
    let inputs: [u64; 4] = [
        0xffff_ffff_fedc_ba98,
        0x1234_5678_7654_3210,
        0xffff_ffff_89ab_cd45,
        0x1122_3344_5566_7788,
    ];
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        for (count, width) in [(2, 4), (4, 2), (2, 2), (4, 1), (2, 1)] {
            let stores: Vec<_> = (0..count)
                .rev()
                .map(|lane| (8 + lane * width, width))
                .collect();
            let function = frame_accesses(&environment, &stores, (8, count * width), false);
            let result = forward(&environment, function).unwrap();
            let mut expected = [0; 8];
            for (bytes, value) in expected
                .chunks_exact_mut(width as usize)
                .zip(inputs[..stores.len()].iter().rev())
            {
                bytes.copy_from_slice(&value.to_le_bytes()[..width as usize]);
            }
            assert_eq!(
                evaluate(&result, &inputs[..stores.len()]),
                u64::from_le_bytes(expected)
            );
        }
    }
}

#[test]
fn extracts_signed_and_unsigned_subwords_at_constant_offsets() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        for width in [1, 2, 4] {
            for offset in [0, 1, 2, 4] {
                for signed in [false, true] {
                    let function =
                        frame_accesses(&environment, &[(8, 8)], (8 + offset, width), signed);
                    let result = forward(&environment, function).unwrap();
                    for input in [0xfeed_baad_dedc_9a81_u64, 0x0123_4567_1234_5678] {
                        let bytes = &input.to_le_bytes()[offset as usize..][..width as usize];
                        let fill = if signed && bytes.last().unwrap() & 0x80 != 0 {
                            0xff
                        } else {
                            0
                        };
                        let mut expected = [fill; 8];
                        expected[..bytes.len()].copy_from_slice(bytes);
                        assert_eq!(evaluate(&result, &[input]), u64::from_le_bytes(expected));
                    }
                }
            }
        }
    }
}

#[test]
fn pairs_frame_halves_in_address_order_for_each_available_encoding() {
    let avx = X86FeatureSet::from_feature(X86TargetFeature::Avx).with_implied();
    for (target, features) in [
        (NativeTarget::linux_arm64(), X86FeatureSet::EMPTY),
        (NativeTarget::linux_x64(), avx),
        (NativeTarget::linux_x64(), X86FeatureSet::EMPTY),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        let function = frame_accesses(&environment, &[(16, 8), (8, 8)], (8, 16), false);
        let result = forward_with_features(&environment, function, features).unwrap();
        let body = &result.blocks[0].instructions;
        let replacement = body.iter().find(|row| row.id == LOAD).unwrap();
        assert_eq!(
            result.virtual_registers[2].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: LOAD,
                operand: 2
            }
        );
        let mut halves = [VirtualRegisterId(1), VirtualRegisterId(0)];
        if target == NativeTarget::linux_x64() && features == X86FeatureSet::EMPTY {
            assert_eq!(
                replacement.kind,
                Kind::PackedSseBinary128Reg {
                    operation: SseIntegerOp::UnpackLowQuadwords
                }
            );
            for (register, movement) in halves.iter_mut().zip(&body[2..4]) {
                assert_eq!(movement.kind, Kind::PackedFromGpr64ZeroExtend);
                assert_eq!(movement.operands[0].virtual_register, *register);
                *register = movement.operands[1].virtual_register;
            }
            assert_ne!(halves[0], halves[1]);
        } else {
            assert_eq!(replacement.kind, Kind::PackedFromGpr64Pair);
            assert_eq!(
                Some(replacement.constraint),
                environment.selected_keys_ref().packed_from_gpr64_pair
            );
        }
        assert_eq!(replacement.operands[0].virtual_register, halves[0]);
        assert_eq!(replacement.operands[1].virtual_register, halves[1]);
        let overwritten = frame_accesses(&environment, &[(8, 8), (10, 2), (16, 8)], (8, 16), false);
        assert!(forward_with_features(&environment, overwritten, features).is_none());
        let mut used_scratch = frame_accesses(&environment, &[(8, 8), (16, 8)], (8, 16), false);
        let address = used_scratch.blocks[0].instructions[2].operands[1].virtual_register;
        terminator_instruction_mut(&mut used_scratch.blocks[1].terminator).operands[0]
            .virtual_register = address;
        assert!(forward_with_features(&environment, used_scratch, features).is_none());
    }
}

#[test]
fn refuses_gaps_overlaps_aliases_and_escaped_storage() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    for stores in [
        &[(8, 4), (13, 4)][..],
        &[(8, 4), (11, 4)],
        &[(8, 4), (9, 1), (12, 4)],
    ] {
        let function = frame_accesses(&environment, stores, (8, 8), false);
        assert!(forward(&environment, function).is_none());
    }
    let straddling = frame_accesses(&environment, &[(8, 8)], (13, 4), false);
    assert!(forward(&environment, straddling).is_none());
    let mut escaped = frame_accesses(&environment, &[(8, 4), (12, 4)], (8, 8), false);
    escaped.local_storage_slots[0].reason =
        StackSlotReason::EscapedAddress(PlaceId::new(1).unwrap());
    assert!(forward(&environment, escaped).is_none());
}

#[test]
fn intervening_call_blocks_private_frame_forwarding() {
    let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let mut function = frame_accesses(&environment, &[(8, 4), (12, 4)], (8, 8), false);
    assert!(forward(&environment, function.clone()).is_some());
    let mut call = caller_and_callee(&environment).caller.blocks[0].instructions[0].clone();
    assert!(call.kind.is_call_or_barrier());
    call.id = SelectedInstructionId(100);
    let body = &mut function.blocks[0].instructions;
    let load = body.pop().unwrap();
    body.push(call);
    body.push(load);
    assert!(forward(&environment, function).is_none());
}
