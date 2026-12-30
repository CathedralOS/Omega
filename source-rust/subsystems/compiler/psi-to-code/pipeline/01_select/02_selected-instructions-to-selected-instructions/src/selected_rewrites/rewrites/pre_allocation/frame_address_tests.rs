use super::{
    frame_forwarding_tests::{LOAD, forward, frame_accesses},
    *,
};
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::{
    FrameStorageSlotId, SelectedInstructionId, SelectedInstructionKind as Kind,
    SelectedMemoryAccessRole as Role, VirtualRegisterId, VirtualRegisterOrigin,
};

#[test]
fn packed_pointer_read_requires_a_private_frame_base() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys_ref();
    let mut function = frame_accesses(&environment, &[(8, 8), (16, 8)], (8, 16), false);
    // The pointer forms below replace the three frame address scratch defs.
    function.virtual_registers.truncate(4);
    let slot = function.local_storage_slots[0].id;
    let mut pointer = function.virtual_registers[0].clone();
    let base = VirtualRegisterId(function.virtual_registers.len() as u32);
    let address = SelectedInstructionId(8);
    pointer.id = base;
    pointer.origin = VirtualRegisterOrigin::InstructionScratch {
        instruction: address,
        operand: 0,
    };
    function.virtual_registers.push(pointer);
    let output = VirtualRegisterId(2);
    function.virtual_registers[2].origin = VirtualRegisterOrigin::InstructionScratch {
        instruction: LOAD,
        operand: 1,
    };
    let body = &mut function.blocks[0].instructions;
    body.insert(
        0,
        instruction(
            address,
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            environment.constraint(keys.frame_address.unwrap()).unwrap(),
            &[base],
        ),
    );
    for (lane, offset) in [8, 16].into_iter().enumerate() {
        let store = &mut body[lane + 1];
        *store = instruction(
            store.id,
            Kind::Store {
                byte_offset: offset,
                byte_size: 8,
            },
            environment.constraint(keys.store.unwrap()).unwrap(),
            &[base, VirtualRegisterId(lane as u32)],
        );
    }
    body[3] = instruction(
        LOAD,
        Kind::PackedLoad128 { byte_offset: 8 },
        environment
            .constraint(keys.packed_load_128.unwrap())
            .unwrap(),
        &[base, output],
    );
    function.memory_accesses[0].role = Role::WritePlace;
    function.memory_accesses[1].role = Role::WritePlace;
    function.memory_accesses[2].role = Role::ReadPlace;
    let mut address_row = function.memory_accesses[0].clone();
    address_row.role = Role::AddressLocal { slot };
    address_row.byte_count = 32;
    address_row.byte_offset = 0;
    address_row.instruction = address;
    function.memory_accesses.push(address_row);
    assert!(forward(&environment, function.clone()).is_some());

    let mut incoming = function.clone();
    incoming.virtual_registers[base.0 as usize].origin = incoming.virtual_registers[0].origin;
    assert!(forward(&environment, incoming).is_none());
    let mut mismatch = function.clone();
    mismatch.memory_accesses[1].byte_offset = 15;
    assert!(forward(&environment, mismatch).is_none());
    let mut alias = function.clone();
    alias.memory_accesses[1].role = Role::WriteBacking;
    assert!(forward(&environment, alias).is_none());
    // Publishing the address as data invalidates the proof for the entire slot.
    let mut escape = function.blocks[0].instructions[1].clone();
    escape.id = SelectedInstructionId(9);
    escape.operands[1].virtual_register = base;
    let mut write = function.memory_accesses[0].clone();
    write.instruction = escape.id;
    function.memory_accesses.push(write);
    function.blocks[0].instructions.push(escape);
    assert!(forward(&environment, function).is_none());
}

#[test]
fn register_clobbers_and_live_condition_flags_block_combining() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let keys = environment.selected_keys_ref();
    let function = frame_accesses(&environment, &[(8, 4), (12, 4)], (8, 8), false);
    let mut clobber = function.clone();
    clobber.blocks[0].instructions.insert(
        1,
        instruction(
            SelectedInstructionId(5),
            Kind::CopyI64,
            environment.constraint(keys.copy_i64).unwrap(),
            &[VirtualRegisterId(1), VirtualRegisterId(0)],
        ),
    );
    assert!(forward(&environment, clobber).is_none());

    let mut live = function;
    let flags = &environment
        .constraint(keys.compare_i64)
        .unwrap()
        .implicit_defs;
    assert!(!flags.is_empty());
    selected_instructions::terminator_instruction_mut(&mut live.blocks[1].terminator)
        .implicit_uses = flags.as_slice().into();
    assert!(forward(&environment, live).is_none());
}

#[test]
fn frontier_tracks_inserted_extensions_and_the_following_sign_extension() {
    let environment =
        baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
    let function = frame_accesses(
        &environment,
        &[(8, 1), (9, 1), (10, 1), (11, 1)],
        (8, 4),
        true,
    );
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.functions = vec![function.clone()].into();
    let policy =
        PreAllocationPolicy::STORED_LOAD_FORWARDING.union(PreAllocationPolicy::REDUNDANT_EXTENSION);
    let mut frontier = CandidateFrontier::new(policy, &plan);
    let load = frontier
        .pending
        .iter()
        .find(|candidate| candidate.site.instruction(&plan).unwrap().id == LOAD)
        .unwrap()
        .site;
    let previous = function.blocks[0].instructions.len();
    plan.functions[0] = forward(&environment, function).unwrap();
    frontier.committed(load, previous, &plan).unwrap();
    let rebuilt = CandidateFrontier::new(policy, &plan);
    assert!(
        frontier
            .pending
            .iter()
            .map(PendingCandidate::order)
            .eq(rebuilt.pending.iter().map(PendingCandidate::order))
    );
}
