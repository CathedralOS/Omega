// Unit tests for normalized foreign-call return transport, floating-control envelopes, and private spill reloads.

use super::*;
use crate::{
    FrameStorageSlotId, SelectedBlockId, SelectedInstructionId, SelectedOperand, VirtualRegister,
};
use register_model::{RegisterClassId, RegisterConstraintFamily, RegisterConstraintKey};
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, OperationId, ScalarType, ValueId};

fn hosted_return() -> (
    SelectedFunction,
    SelectedBlock,
    SelectedNormalizedForeignCall,
) {
    use semantic_vocabulary::{BlockId, BoundaryMachineId, EdgeId};
    use target_vocabulary::{
        NativeBindingExecution, NormalizedForeignCallBinding, NormalizedForeignCallMechanism,
        TargetBoundaryResult,
    };

    let operation = OperationId::new(17).unwrap();
    let boundary = BoundaryMachineId::new(3).unwrap();
    let target = target::TargetProfile::LinuxX64;
    let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        calling_conventions::CallingPolicy::native_for_target(target.native_target()),
        &calling_conventions::CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let locator = target::normalize_foreign_locator(
        target::ForeignLocatorCandidate::ElfVersioned {
            object: b"libc.so.6".to_vec(),
            symbol: b"leaf".to_vec(),
            version: b"GLIBC_2.0".to_vec(),
        },
        target,
    )
    .unwrap();
    let record = SelectedNormalizedForeignCall {
        transport: Default::default(),
        instruction: SelectedInstructionId(1),
        invocation_site: operation.into(),
        call: target_vocabulary::LegalizedNormalizedForeignCall {
            suspension_crossing: None,
            boundary,
            provider_execution: target_vocabulary::ExternalExecutionBinding::NativeBinding(
                NativeBindingExecution::from_commitments([1; 32], [2; 32], [3; 32]).unwrap(),
            ),
            binding: NormalizedForeignCallBinding {
                boundary_entry_plan: plan,
                mechanism: NormalizedForeignCallMechanism::BuildImport {
                    stack: target_vocabulary::NativeBindingStack::Hosted,
                    locator,
                    receipt: [1; 32],
                    requirement_identity: "Foreign::leaf".into(),
                },
            },
            scalar_arguments: Default::default(),
            structural_arguments: Default::default(),
            structural_indices: Default::default(),
            descriptor_input: None,
            result: TargetBoundaryResult::Unit,
            callbacks: Default::default(),
        },
        effect: operation_evidence::provenance::EffectLink {
            input: 1,
            output: 2,
        },
        ownership: Vec::new(),
    };
    let slot = LocalStorageSlotId::Boundary { operation };
    let block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: crate::SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            control_instruction(
                0,
                SelectedInstructionKind::SaveFloatingControl { slot: slot.into() },
                operation,
            ),
            control_instruction(
                1,
                SelectedInstructionKind::NormalizedForeignCall {
                    boundary,
                    ordinal: 0,
                },
                operation,
            ),
            control_instruction(
                2,
                SelectedInstructionKind::RestoreFloatingControl { slot: slot.into() },
                operation,
            ),
        ],
        terminator: crate::SelectedTerminator::Return {
            instruction: control_instruction(3, SelectedInstructionKind::ReturnUnit, operation),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(crate::SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: vec![crate::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: crate::StackSlotReason::for_test_slot(slot),
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: vec![record.clone()],
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: block.id,
        blocks: vec![block.clone()].into(),
    };
    (function, block, record)
}

fn control_instruction(
    id: u32,
    kind: SelectedInstructionKind,
    operation: OperationId,
) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: crate::SelectedInstructionProvenance::from_data(
            crate::SelectedInstructionProvenanceData {
                operations: vec![operation],
                ..Default::default()
            },
        ),
    }
}

#[test]
fn hosted_import_return_requires_its_exact_control_restore() {
    let (function, mut block, record) = hosted_return();
    assert!(record.call.binding.same_stack_contribution().is_none());
    let transport = resolve(&function, &block, &record).unwrap();
    assert_eq!(
        save_position(
            &function,
            &block,
            &record,
            transport.call_position,
            SpillRows::default()
        ),
        Some(0)
    );
    assert_eq!(transport.restore_position, Some(2));
    assert_eq!(transport.normalization_position, 3);
    block.instructions[2].provenance.clear_operations();
    block.instructions[2]
        .provenance
        .push_operation(OperationId::new(23).unwrap());
    assert!(resolve(&function, &block, &record).is_none());
    block.instructions.pop();
    assert!(resolve(&function, &block, &record).is_none());
}

// The slot name identifies the first register assigned to that storage.
// A later store can make it the home of a different value.
#[test]
fn hosted_save_checks_the_last_store_before_a_direct_spill_reload() {
    let (mut function, mut block, record, row) = hosted_spill_reload();
    let operation = record.invocation_site.operation().unwrap();
    let slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(0),
    };
    let source_value = ValueId::new(18).unwrap();
    let mut store = control_instruction(
        5,
        SelectedInstructionKind::Store64 {
            slot: Local(slot).into(),
            byte_offset: 0,
        },
        operation,
    );
    store.provenance = Default::default();
    let registers = &mut std::sync::Arc::make_mut(&mut function.contracts).virtual_registers;
    let value = VirtualRegisterId(2);
    let scratch = VirtualRegisterId(3);
    registers.push(VirtualRegister {
        id: value,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value,
            parameter_index: 1,
        },
        ..registers[0].clone()
    });
    registers.push(VirtualRegister {
        id: scratch,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: store.id,
            operand: 1,
        },
        ..registers[0].clone()
    });
    let output = block.instructions[1].operands[0];
    store.operands = [
        SelectedOperand {
            virtual_register: value,
            access: RegisterOperandAccess::Use,
            ..output
        },
        SelectedOperand {
            operand: 1,
            virtual_register: scratch,
            early_clobber: true,
            ..output
        },
    ]
    .into();
    let mut first = store.clone();
    first.id = SelectedInstructionId(6);
    first.operands[0].virtual_register = VirtualRegisterId(0);
    block.instructions.insert(0, first);
    block.instructions.insert(1, store.clone());
    let position = |function: &SelectedFunction, block: &SelectedBlock| {
        save_position(
            function,
            block,
            &record,
            4,
            SpillRows {
                word: Some(&row),
                ..Default::default()
            },
        )
    };
    // The original value has already been overwritten.
    assert_eq!(position(&function, &block), None);
    std::sync::Arc::make_mut(&mut function.contracts).virtual_registers[1].origin =
        VirtualRegisterOrigin::InstructionResult {
            instruction: block.instructions[3].id,
            source_value,
        };
    assert_eq!(position(&function, &block), Some(2));
    block.instructions.swap(0, 1);
    assert_eq!(position(&function, &block), None);
    block.instructions.swap(0, 1);
    block.instructions[1].provenance.push_operation(operation);
    assert_eq!(position(&function, &block), None);
    block.instructions[1] = store;
    block.instructions[1].kind = SelectedInstructionKind::Store64 {
        slot: Local(slot).into(),
        byte_offset: 1,
    };
    assert_eq!(position(&function, &block), None);
}

fn hosted_spill_reload() -> (
    SelectedFunction,
    SelectedBlock,
    SelectedNormalizedForeignCall,
    register_model::RegisterInstructionConstraint,
) {
    let (mut function, mut block, record) = hosted_return();
    let operation = record.invocation_site.operation().unwrap();
    let victim = VirtualRegisterId(0);
    let reload = VirtualRegisterId(1);
    let slot = LocalStorageSlotId::Spill { register: victim };
    let source_value = ValueId::new(17).unwrap();
    let mut load = control_instruction(
        4,
        SelectedInstructionKind::Load64Frame {
            slot: Local(slot).into(),
            byte_offset: 0,
        },
        operation,
    );
    load.provenance = Default::default();
    let row = register_model::RegisterInstructionConstraint {
        id: register_model::RegisterConstraintId(1),
        key: RegisterConstraintKey::instruction(7),
        operands: vec![register_model::RegisterOperandConstraint {
            operand: 0,
            access: RegisterOperandAccess::Def,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }],
        implicit_uses: vec![register_model::RegisterUnitId(4)],
        implicit_defs: Default::default(),
        clobbers: vec![register_model::RegisterUnitId(5)],
    };
    load.constraint = row.key;
    load.implicit_uses = row.implicit_uses.as_slice().into();
    load.clobbers = row.clobbers.as_slice().into();
    load.operands.push(SelectedOperand {
        operand: 0,
        virtual_register: reload,
        access: RegisterOperandAccess::Def,
        class: RegisterClassId(0),
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    });
    let source = VirtualRegister {
        id: victim,
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        class: RegisterClassId(0),
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value,
            parameter_index: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let output = VirtualRegister {
        id: reload,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: load.id,
            source_value,
        },
        ..source.clone()
    };
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    contracts.virtual_registers = vec![source, output];
    contracts
        .local_storage_slots
        .push(crate::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: crate::StackSlotReason::for_test_slot(slot),
        });
    block.instructions.insert(1, load);
    (function, block, record, row)
}

#[test]
fn hosted_save_accepts_only_a_private_direct_spill_reload() {
    let (mut function, mut block, record, row) = hosted_spill_reload();
    let operation = record.invocation_site.operation().unwrap();
    let reload = VirtualRegisterId(1);
    let slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(0),
    };
    let load = block.instructions[1].clone();
    let position = |function: &SelectedFunction, block: &SelectedBlock| {
        save_position(
            function,
            block,
            &record,
            2,
            SpillRows {
                word: Some(&row),
                ..Default::default()
            },
        )
    };
    assert_eq!(position(&function, &block), Some(0));
    assert_eq!(
        save_position(&function, &block, &record, 2, SpillRows::default()),
        None
    );
    block.instructions[1]
        .clobbers
        .push(register_model::RegisterUnitId(6));
    assert_eq!(position(&function, &block), None);
    block.instructions[1] = load.clone();
    block.instructions[1].implicit_uses.clear();
    assert_eq!(position(&function, &block), None);
    block.instructions[1] = load.clone();
    block.instructions[1].constraint = RegisterConstraintKey::instruction(8);
    assert_eq!(position(&function, &block), None);
    block.instructions[1] = load.clone();

    for (slot, byte_offset) in [
        (LocalStorageSlotId::Boundary { operation }, 0),
        (slot, 1),
        (LocalStorageSlotId::Spill { register: reload }, 0),
    ] {
        block.instructions[1].kind = SelectedInstructionKind::Load64Frame {
            slot: Local(slot).into(),
            byte_offset,
        };
        assert_eq!(position(&function, &block), None);
    }
    block.instructions[1] = load.clone();
    block.instructions[1]
        .provenance
        .push_operation(OperationId::new(8).unwrap());
    assert_eq!(position(&function, &block), None);
    block.instructions[1] = load.clone();
    block.instructions[1].operands[0].access = RegisterOperandAccess::Use;
    assert_eq!(position(&function, &block), None);
    block.instructions[1] = load;
    let origin = function.virtual_registers[1].origin;
    std::sync::Arc::make_mut(&mut function.contracts).virtual_registers[1].origin =
        VirtualRegisterOrigin::InstructionResult {
            instruction: block.instructions[1].id,
            source_value: ValueId::new(18).unwrap(),
        };
    assert_eq!(position(&function, &block), None);
    std::sync::Arc::make_mut(&mut function.contracts).virtual_registers[1].origin = origin;
    std::sync::Arc::make_mut(&mut function.contracts).local_storage_slots[1].byte_size = 4;
    assert_eq!(position(&function, &block), None);
}

#[test]
fn private_spills_preserve_structural_offsets_and_scratch_origins() {
    let place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let observed = |byte_offset| VirtualRegisterOrigin::StructuralObservation {
        instruction: SelectedInstructionId(9),
        place,
        byte_offset,
    };
    let parameter = VirtualRegisterOrigin::StructuralParameter {
        place,
        parameter_index: 0,
    };
    let transport = VirtualRegisterOrigin::AbiTransport {
        instruction: SelectedInstructionId(6),
        place,
        byte_offset: 8,
    };
    assert!(restates_spill(parameter, observed(0)));
    assert!(!restates_spill(parameter, observed(8)));
    assert!(restates_spill(transport, observed(8)));
    assert!(!restates_spill(transport, observed(0)));
    let scratch = |operand| VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(12),
        operand,
    };
    assert!(restates_spill(scratch(1), scratch(0)));
    assert!(!restates_spill(scratch(0), scratch(1)));
    assert!(!restates_spill(parameter, scratch(0)));
}

#[test]
fn syscall_return_needs_no_user_space_control_envelope() {
    let (function, mut block, mut record) = hosted_return();
    record.call.binding.mechanism = target_vocabulary::NormalizedForeignCallMechanism::SystemCall(
        target_vocabulary::NormalizedSystemCallBinding {
            target: target::TargetProfile::LinuxX64,
            number: 39,
            requirement_identity: "Foreign::leaf".into(),
            execution: target_vocabulary::NormalizedForeignExecution::NativeBinding([1; 32]),
        },
    );
    block
        .instructions
        .retain(|instruction| instruction.id == record.instruction);
    let transport = resolve(&function, &block, &record).unwrap();
    assert_eq!(transport.restore_position, None);
    assert_eq!(transport.normalization_position, 1);
}

#[test]
fn external_completion_has_no_control_restore_continuation() {
    let (function, mut block, mut record) = hosted_return();
    let edge = semantic_vocabulary::EdgeId::new(5).unwrap();
    record.invocation_site = semantic_vocabulary::InvocationSite::ExternalCompletion(edge);
    block
        .instructions
        .retain(|instruction| instruction.id == record.instruction);
    let mut trap = control_instruction(
        3,
        SelectedInstructionKind::Crash,
        OperationId::new(17).unwrap(),
    );
    trap.provenance =
        crate::SelectedInstructionProvenance::from_data(crate::SelectedInstructionProvenanceData {
            edges: vec![edge],
            ..Default::default()
        });
    block.terminator = crate::SelectedTerminator::HostedExitProcess {
        instruction: trap,
        completion_edge: edge,
    };
    assert_eq!(
        resolve(&function, &block, &record)
            .unwrap()
            .restore_position,
        None
    );
    let operation = OperationId::new(17).unwrap();
    block.instructions.push(control_instruction(
        2,
        SelectedInstructionKind::RestoreFloatingControl {
            slot: LocalStorageSlotId::Boundary { operation }.into(),
        },
        operation,
    ));
    assert!(resolve(&function, &block, &record).is_none());
}

#[test]
fn scalar_result_buffer_address_rejects_other_storage_and_false_lineage() {
    let operation = OperationId::new(17).unwrap();
    let source_value = ValueId::new(19).unwrap();
    let register = VirtualRegisterId(0);
    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(crate::SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: register,
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
                class: RegisterClassId(0),
                origin: VirtualRegisterOrigin::ScalarAbiAddress {
                    instruction: SelectedInstructionId(3),
                    source_value,
                },
                definition_site: None,
                entry_fixed_view: None,
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: (Vec::new()).into(),
    };
    let address = SelectedInstruction {
        id: SelectedInstructionId(3),
        kind: SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::BoundaryResult { operation })
                .into(),
            byte_offset: 0,
        },
        constraint: RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: (vec![SelectedOperand {
            operand: 0,
            virtual_register: register,
            access: RegisterOperandAccess::Def,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: crate::SelectedInstructionProvenance::from_data(
            crate::SelectedInstructionProvenanceData {
                operations: vec![operation],
                values: vec![source_value],
                ..Default::default()
            },
        ),
    };
    assert_eq!(
        result_buffer_address(&function, &address, operation, source_value),
        Some(register)
    );
    for slot in [
        LocalStorageSlotId::Boundary { operation },
        LocalStorageSlotId::BoundaryResult {
            operation: OperationId::new(23).unwrap(),
        },
    ] {
        let mut changed = address.clone();
        changed.kind = SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot).into(),
            byte_offset: 0,
        };
        assert_eq!(
            result_buffer_address(&function, &changed, operation, source_value),
            None
        );
    }
    let mut shifted = address.clone();
    shifted.kind = SelectedInstructionKind::FrameAddress {
        slot: FrameStorageSlotId::Local(LocalStorageSlotId::BoundaryResult { operation }).into(),
        byte_offset: 1,
    };
    assert_eq!(
        result_buffer_address(&function, &shifted, operation, source_value),
        None
    );
    function.virtual_registers[0].origin = VirtualRegisterOrigin::ScalarAbiAddress {
        instruction: address.id,
        source_value: ValueId::new(29).unwrap(),
    };
    assert_eq!(
        result_buffer_address(&function, &address, operation, source_value),
        None
    );
}

#[test]
fn hosted_stack_argument_reload_requires_the_exact_source_and_type() {
    let (function, mut block, _, row) = hosted_spill_reload();
    let rows = SpillRows {
        word: Some(&row),
        ..Default::default()
    };
    let source = ValueId::new(17).unwrap();
    let value_type = function.virtual_registers[1].scalar_type;
    assert!(reloads_argument(
        &function, &block, 1, rows, source, value_type
    ));
    assert!(!reloads_argument(
        &function,
        &block,
        1,
        rows,
        ValueId::new(18).unwrap(),
        value_type
    ));
    let other = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    assert!(!reloads_argument(&function, &block, 1, rows, source, other));
    block.instructions[1].implicit_uses.clear();
    assert!(!reloads_argument(
        &function, &block, 1, rows, source, value_type
    ));
}

#[test]
fn hosted_float_reload_requires_matching_target_rows_scratch_and_last_writer() {
    use semantic_vocabulary::IeeeFloatFormat;
    for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
        let (mut function, mut block, record, mut row) = hosted_spill_reload();
        let slot = Local(LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        });
        let load = &mut block.instructions[1];
        load.kind = SelectedInstructionKind::LoadFloat64Frame {
            slot: slot.into(),
            byte_offset: 0,
        };
        row.operands
            .push(register_model::RegisterOperandConstraint {
                operand: 1,
                ..row.operands[0]
            });
        row.operands[0].class = RegisterClassId(5);
        load.operands.push(SelectedOperand {
            operand: 1,
            virtual_register: VirtualRegisterId(2),
            ..load.operands[0]
        });
        load.operands[0].class = RegisterClassId(5);
        let mut store_row = row.clone();
        store_row.key = RegisterConstraintKey::instruction(8);
        store_row.operands[0].access = RegisterOperandAccess::Use;
        let mut store = load.clone();
        store.id = SelectedInstructionId(5);
        store.constraint = store_row.key;
        store.kind = SelectedInstructionKind::StoreFloat64Frame {
            slot: slot.into(),
            byte_offset: 0,
        };
        store.operands[0].access = RegisterOperandAccess::Use;
        store.operands[0].virtual_register = VirtualRegisterId(0);
        store.operands[1].virtual_register = VirtualRegisterId(3);
        let registers = &mut std::sync::Arc::make_mut(&mut function.contracts).virtual_registers;
        let scratch = registers[0].clone();
        for value in registers.iter_mut() {
            value.class = RegisterClassId(5);
            value.scalar_type = ScalarType::IeeeFloat(format);
        }
        for instruction in [&*load, &store] {
            registers.push(VirtualRegister {
                id: instruction.operands[1].virtual_register,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: instruction.id,
                    operand: 1,
                },
                ..scratch.clone()
            });
        }
        let rows = SpillRows {
            word: None,
            float_load: Some(&row),
            float_store: Some(&store_row),
        };
        assert_eq!(save_position(&function, &block, &record, 2, rows), Some(0));
        block.instructions.insert(0, store);
        let check = |block: &SelectedBlock, rows| save_position(&function, block, &record, 3, rows);
        assert_eq!(check(&block, rows), Some(1));
        assert_eq!(
            check(
                &block,
                SpillRows {
                    float_store: None,
                    ..rows
                }
            ),
            None
        );
        assert_eq!(
            check(
                &block,
                SpillRows {
                    float_load: None,
                    ..rows
                }
            ),
            None
        );
        for index in [0, 2] {
            let mut bad = block.clone();
            bad.instructions[index].operands[1].virtual_register = VirtualRegisterId(0);
            assert_eq!(check(&bad, rows), None);
            let mut bad = block.clone();
            bad.instructions[index].clobbers.clear();
            assert_eq!(check(&bad, rows), None);
        }
        let mut overwrite = block.instructions[0].clone();
        overwrite.id = SelectedInstructionId(6);
        overwrite.kind = SelectedInstructionKind::Store64 {
            slot: slot.into(),
            byte_offset: 0,
        };
        block.instructions.insert(1, overwrite);
        assert_eq!(save_position(&function, &block, &record, 4, rows), None);
    }
}

#[test]
fn return_result_registers_inline_and_heap_modes_and_save_position_duplicates() {
    let empty = ReturnResultRegisters::new();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
    assert_eq!(empty.as_slice(), &[]);

    let single = ReturnResultRegisters::from_single(VirtualRegisterId(7));
    assert_eq!(single.len(), 1);
    assert_eq!(single.as_slice(), &[VirtualRegisterId(7)]);
    assert_eq!(single, vec![VirtualRegisterId(7)]);

    let mut promoted = ReturnResultRegisters::with_capacity(2);
    for id in 0..6u32 {
        promoted.push(VirtualRegisterId(id));
    }
    let expected: Vec<VirtualRegisterId> = (0..6).map(VirtualRegisterId).collect();
    assert_eq!(promoted.len(), 6);
    assert_eq!(promoted, expected);
    assert_eq!(
        promoted.clone(),
        ReturnResultRegisters::from(expected.clone())
    );
    let mut iter = promoted.into_iter();
    assert_eq!(iter.len(), 6);
    assert_eq!(iter.by_ref().collect::<Vec<_>>(), expected);

    let (function, mut block, record, row) = hosted_spill_reload();
    let rows = SpillRows {
        word: Some(&row),
        float_load: None,
        float_store: None,
    };
    assert_eq!(save_position(&function, &block, &record, 2, rows), Some(0));
    assert_eq!(save_position(&function, &block, &record, 0, rows), None);
    assert_eq!(
        save_position(
            &function,
            &block,
            &record,
            block.instructions.len() + 1,
            rows
        ),
        None
    );

    let dup_save = block.instructions[0].clone();
    block.instructions.push(dup_save);
    assert_eq!(save_position(&function, &block, &record, 2, rows), None);
}

#[test]
fn save_position_rejects_inlined_obligations_on_save_and_private_transport() {
    let (function, base_block, record, row) = hosted_spill_reload();
    let rows = SpillRows {
        word: Some(&row),
        float_load: None,
        float_store: None,
    };
    assert_eq!(
        save_position(&function, &base_block, &record, 2, rows),
        Some(0)
    );

    let mut save_with_inlined = base_block.clone();
    save_with_inlined.instructions[0]
        .provenance
        .push_inlined_obligation(
            MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(4).unwrap(),
        );
    assert_eq!(
        save_position(&function, &save_with_inlined, &record, 2, rows),
        None
    );

    let mut transport_with_inlined = base_block;
    transport_with_inlined.instructions[1]
        .provenance
        .push_inlined_obligation(
            MachineId::new(9).unwrap(),
            semantic_vocabulary::ObligationId::new(5).unwrap(),
        );
    assert_eq!(
        save_position(&function, &transport_with_inlined, &record, 2, rows),
        None
    );
}
