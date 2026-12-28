// Unit tests and synthetic call-reduction builders for `pressure_order`.
use super::*;
use crate::selected_rewrites::test_support::caller_and_callee;
use register_environment::baseline_target_register_environment;
use selected_instruction_analyses::rewriting::instruction;
use selected_instructions::{
    SelectedInstructionId, VirtualRegister, VirtualRegisterId, terminator_instruction_mut,
};
use target::NativeTarget;

pub(crate) fn example(target: NativeTarget, order: [u32; 4]) -> SelectedFunction {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let mut function = caller_and_callee(&environment).caller;
    let mut entry = function.blocks[0].clone();
    let mut terminator = function.blocks[1].terminator.clone();
    let template = function.calls[0].clone();
    let call = entry.instructions[0].kind;
    entry.instructions.clear();
    function.calls.clear();
    function.virtual_registers.clear();
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut emit = |kind, key, registers: &[u32]| {
        let position = SelectedInstructionId(entry.instructions.len() as u32);
        let registers: Vec<_> = registers.iter().copied().map(VirtualRegisterId).collect();
        let row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &registers,
        );
        let output = row.operands.last().unwrap();
        function.virtual_registers.push(VirtualRegister {
            id: output.virtual_register,
            scalar_type: word,
            class: output.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: position,
                operand: output.operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        if kind == call {
            let mut contract = template.clone();
            contract.instruction = position;
            function.calls.push(contract);
        }
        entry.instructions.push(row);
    };
    for number in 0..4 {
        emit(call, keys.call_scalar[0], &[number * 2]);
        emit(Kind::CopyI64, keys.copy_i64, &[number * 2, number * 2 + 1]);
    }
    let mut left = order[0] * 2 + 1;
    for (input, index) in order[1..].iter().zip(8..11) {
        emit(
            Kind::BitwiseXorI64,
            keys.subtract_i64,
            &[left, input * 2 + 1, index],
        );
        left = index;
    }
    let last = terminator_instruction_mut(&mut terminator);
    last.id = SelectedInstructionId(11);
    last.operands[0].virtual_register = VirtualRegisterId(10);
    entry.terminator = terminator;
    function.blocks = vec![entry].into();
    function
}

#[test]
fn expression_order_and_issue_order_are_independent() {
    let ready = Mode::parse("ready").unwrap();
    let combined = Mode::parse("combined").unwrap();
    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        let sequential = example(target, [0, 1, 2, 3]);
        let (earlier, _, _, changed, moved) = plan(&sequential, ready).unwrap();
        assert_eq!((changed, moved), (false, 2));
        assert!(certificate::valid(&sequential, &earlier, false, true));
        assert_eq!((cost(&sequential).peak, cost(&earlier).peak), (4, 2));
        let delayed = example(target, [0, 3, 1, 2]);
        assert!(plan(&delayed, ready).is_none());
        let (permuted, _, _, _, _) = plan(&delayed, Mode::parse("algebra").unwrap()).unwrap();
        assert!(certificate::valid(&delayed, &permuted, true, false));
        assert_eq!(cost(&permuted).peak, 4);
        let (folded, _, _, _, _) = plan(&delayed, combined).unwrap();
        assert!(certificate::valid(&delayed, &folded, true, true));
        assert!(!certificate::valid(&delayed, &folded, false, true));
        assert_eq!(cost(&folded).peak, 2);
    }
}

#[test]
fn reject_changed_effects_missing_leaves_and_illegal_sources() {
    let mode = Mode::parse("combined").unwrap();
    let original = example(NativeTarget::windows_x64(), [0, 3, 1, 2]);
    let (candidate, _, _, _, _) = plan(&original, mode).unwrap();
    let mut edited = candidate.clone();
    edited.blocks[0].instructions.swap(0, 2);
    assert!(!certificate::valid(&original, &edited, true, true));
    let mut edited = candidate.clone();
    edited.blocks[0].instructions[4].operands[0].virtual_register = VirtualRegisterId(3);
    assert!(!certificate::valid(&original, &edited, true, true));
    let mut edited = candidate.clone();
    edited.calls[0].effect.output += 1;
    assert!(!certificate::valid(&original, &edited, true, true));
    for change in 0..5 {
        let mut invalid = original.clone();
        match change {
            0 => invalid.blocks[0].instructions[8].kind = Kind::WrappingSubtractI64,
            1 => {
                invalid.blocks[0].instructions[9].operands[1].virtual_register =
                    VirtualRegisterId(1)
            }
            2 => invalid.blocks[0].instructions[8]
                .provenance
                .obligations
                .push(semantic_vocabulary::ObligationId::new(1).unwrap()),
            3 => invalid.blocks[0].instructions[8].operands[0].tied_to = Some(1),
            _ => {
                invalid.virtual_registers[1].scalar_type =
                    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
            }
        }
        assert!(plan(&invalid, mode).is_none());
    }
}

#[test]
fn stop_at_the_first_exhausted_resource_and_reindex_call_contracts() {
    let original = example(NativeTarget::windows_x64(), [0, 3, 1, 2]);
    let combined = Mode::parse("combined").unwrap();
    for (limits, count) in [
        ([1, 2, 1000, 2], 0),
        ([1000, 2, 1, 2], 0),
        ([1000, 1, 1000, 2], 1),
        ([1000, 2, 1000, 1], 1),
        ([1000, 2, 1000, 2], 2),
    ] {
        let [visits, candidates, checks, commits] = limits;
        let budget = OptimizationWorkBudget::new(visits, candidates, checks, commits, 1).unwrap();
        let mut input = [original.clone(), original.clone()];
        assert_eq!(apply(&mut input, combined, budget), count);
        for function in &input[..count] {
            assert_eq!(cost(function).peak, 2);
            assert!(function.ids_are_positions());
            let ids: Vec<_> = function
                .instructions()
                .filter(|row| matches!(row.kind, Kind::CallScalar { .. }))
                .map(|row| row.id)
                .collect();
            assert_eq!(ids.len(), 4);
            for (contract, expected) in function.calls.iter().zip(ids) {
                assert_eq!(contract.instruction, expected);
            }
        }
        assert!(input[count..].iter().all(|function| function == &original));
    }
}

#[test]
fn keep_terminal_reads_and_reject_observers_of_moved_flags() {
    let combined = Mode::parse("combined").unwrap();
    let mut original = example(NativeTarget::windows_x64(), [0, 3, 1, 2]);
    let flags = original.blocks[0].instructions[8].clobbers[0];
    let stack = original.blocks[0].instructions[0].implicit_uses[0];
    assert_ne!(flags, stack);
    terminator_instruction_mut(&mut original.blocks[0].terminator)
        .implicit_uses
        .push(stack);
    let (candidate, _, _, _, _) = plan(&original, combined).unwrap();
    assert!(certificate::valid(&original, &candidate, true, true));
    original.blocks[0].instructions[4].implicit_uses.push(flags);
    let (interfering, _, _, _, _) = plan(&original, combined).unwrap();
    assert!(!certificate::valid(&original, &interfering, true, true));
}

#[test]
fn wrapping_subtraction_keeps_the_minuend_and_left_spine() {
    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        let mut original = example(target, [1, 3, 0, 2]);
        for row in &mut original.blocks[0].instructions[8..] {
            row.kind = Kind::WrappingSubtractI64;
        }
        let mode = Mode::parse("combined").unwrap();
        let (ordered, _, _, regrouped, _) = plan(&original, mode).unwrap();
        assert!(regrouped);
        assert!(certificate::valid(&original, &ordered, true, true));
        assert_eq!(cost(&ordered).peak, 2);
        let first = ordered.instructions().find(|row| reduction(row)).unwrap();
        assert_eq!(first.operands[0].virtual_register, VirtualRegisterId(3));
        assert_eq!(first.operands[1].virtual_register, VirtualRegisterId(1));
        for index in 0..3 {
            let mut changed = ordered.clone();
            let row = changed.blocks[0]
                .instructions
                .iter_mut()
                .filter(|row| reduction(row))
                .nth(index)
                .unwrap();
            let left = row.operands[0].virtual_register;
            row.operands[0].virtual_register = row.operands[1].virtual_register;
            row.operands[1].virtual_register = left;
            assert!(!certificate::valid(&original, &changed, true, true));
        }
        let mut right_nested = original.clone();
        let row = &mut right_nested.blocks[0].instructions[9];
        let partial = row.operands[0].virtual_register;
        row.operands[0].virtual_register = row.operands[1].virtual_register;
        row.operands[1].virtual_register = partial;
        assert!(plan(&right_nested, mode).is_none());
    }
}

#[test]
fn regrouping_keeps_work_at_its_operation_and_rejects_a_tampered_record() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use semantic_vocabulary::OperationId;

    let mut input = example(NativeTarget::windows_x64(), [0, 3, 1, 2]);
    for (site, row) in (51..).zip(input.blocks[0].instructions[8..].iter_mut()) {
        let operation = OperationId::new(site).unwrap();
        row.provenance.operations.push(operation);
        row.provenance.work.push(WorkSettlement {
            site: PsiProvenance::Operation(operation),
            units: 1,
        });
    }
    let (mut output, _, _, _, _) = plan(&input, Mode::parse("combined").unwrap()).unwrap();
    assert!(certificate::valid(&input, &output, true, true));
    let first = output.blocks[0]
        .instructions
        .iter_mut()
        .find(|row| reduction(row))
        .unwrap();
    first.provenance.work.clear();
    assert!(!certificate::valid(&input, &output, true, true));
}

fn example_chain(target: NativeTarget, order: &[u32]) -> SelectedFunction {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let mut function = caller_and_callee(&environment).caller;
    let mut entry = function.blocks[0].clone();
    let mut terminator = function.blocks[1].terminator.clone();
    let template = function.calls[0].clone();
    let call = entry.instructions[0].kind;
    entry.instructions.clear();
    function.calls.clear();
    function.virtual_registers.clear();
    let word = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut emit = |kind, key, registers: &[u32]| {
        let position = SelectedInstructionId(entry.instructions.len() as u32);
        let registers: Vec<_> = registers.iter().copied().map(VirtualRegisterId).collect();
        let row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &registers,
        );
        let output = row.operands.last().unwrap();
        function.virtual_registers.push(VirtualRegister {
            id: output.virtual_register,
            scalar_type: word,
            class: output.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: position,
                operand: output.operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        if kind == call {
            let mut contract = template.clone();
            contract.instruction = position;
            function.calls.push(contract);
        }
        entry.instructions.push(row);
    };
    let count = order.len() as u32;
    for number in 0..count {
        emit(call, keys.call_scalar[0], &[number * 2]);
        emit(Kind::CopyI64, keys.copy_i64, &[number * 2, number * 2 + 1]);
    }
    let mut left = order[0] * 2 + 1;
    let first_reduction_register = count * 2;
    for (offset, &input) in order[1..].iter().enumerate() {
        let out_register = first_reduction_register + offset as u32;
        emit(
            Kind::BitwiseXorI64,
            keys.subtract_i64,
            &[left, input * 2 + 1, out_register],
        );
        left = out_register;
    }
    let last = terminator_instruction_mut(&mut terminator);
    last.id = SelectedInstructionId(entry.instructions.len() as u32);
    last.operands[0].virtual_register = VirtualRegisterId(left);
    entry.terminator = terminator;
    function.blocks = vec![entry].into();
    function
}

#[test]
fn hoisted_scratch_handles_large_and_mixed_function_batches() {
    let target = NativeTarget::windows_x64();
    let reversed_40: Vec<u32> = (0..40).rev().collect();
    let large = example_chain(target, &reversed_40);
    assert_eq!(large.blocks[0].instructions.len(), 119);
    assert_eq!(large.virtual_registers.len(), 119);
    assert_eq!(cost(&large).peak, 40);

    // Negative twin in the middle of the batch: duplicate leaf use must fail
    // planning without poisoning the shared scratch for the next function.
    let mut rejected = example(target, [0, 3, 1, 2]);
    rejected.blocks[0].instructions[9].operands[1].virtual_register =
        rejected.blocks[0].instructions[8].operands[1].virtual_register;
    let rejected_snapshot = rejected.clone();

    let small = example(target, [3, 0, 1, 2]);
    assert_eq!(cost(&small).peak, 4);

    let mut batch = [large, rejected, small];
    let accepted = apply(
        &mut batch,
        Mode::parse("combined").unwrap(),
        OptimizationWorkBudget::new(65_536, 256, 65_536, 64, 16).unwrap(),
    );
    assert_eq!(accepted, 2);
    assert_eq!(cost(&batch[0]).peak, 2);
    assert_eq!(batch[1], rejected_snapshot);
    assert_eq!(cost(&batch[2]).peak, 2);
}

pub(crate) fn load_fold() -> SelectedFunction {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let mut function = example(target, [0, 1, 2, 3]);
    function.calls.clear();
    function.virtual_registers.truncate(1);
    function.virtual_registers[0].origin = VirtualRegisterOrigin::EntryParameter {
        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
        parameter_index: 0,
    };
    function.blocks[0].instructions.clear();
    let mut emit = |kind, key, inputs: &[u32]| {
        let position = SelectedInstructionId(function.blocks[0].instructions.len() as u32);
        let result = VirtualRegisterId(function.virtual_registers.len() as u32);
        let operands: Vec<_> = inputs
            .iter()
            .copied()
            .map(VirtualRegisterId)
            .chain([result])
            .collect();
        let row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &operands,
        );
        let mut register = function.virtual_registers[0].clone();
        register.id = result;
        register.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction: position,
            operand: row.operands.last().unwrap().operand,
        };
        function.virtual_registers.push(register);
        function.blocks[0].instructions.push(row);
        result.0
    };
    for offset in 0..18 {
        emit(
            Kind::Load64 {
                byte_offset: offset * 8,
            },
            keys.load64.unwrap(),
            &[0],
        );
    }
    let mut accumulator = emit(Kind::CopyI64, keys.copy_i64, &[1]);
    for input in 2..=18 {
        accumulator = emit(Kind::WrappingAddI64, keys.add_i64, &[accumulator, input]);
    }
    let terminal = terminator_instruction_mut(&mut function.blocks[0].terminator);
    terminal.id = SelectedInstructionId(36);
    terminal.operands[0].virtual_register = VirtualRegisterId(accumulator);
    function
}

#[test]
fn pressure_schedule_preserves_load_order_and_reaches_budget() {
    let original = load_fold();
    let mut function = original.clone();
    let schedule = |function: &mut SelectedFunction, capacity, mut visits| {
        dag::schedule(
            function,
            &Capacity::scalar(capacity),
            &mut visits,
            &mut 65536,
            &mut 4,
        )
    };
    assert_eq!(cost(&function).peak, 18);
    assert!(!schedule(&mut function, 18, 65536));
    assert!(!schedule(&mut function, 14, 4));
    assert_eq!(function, original);
    assert!(schedule(&mut function, 14, 65536));
    assert!(cost(&function).peak <= 14);
    let loads = |body: &SelectedFunction| {
        body.instructions()
            .filter(|row| matches!(row.kind, Kind::Load64 { .. }))
            .map(|row| row.kind)
            .collect::<Vec<_>>()
    };
    assert_eq!(loads(&function), loads(&original));
    let mut repeated = original.clone();
    assert!(schedule(&mut repeated, 14, 65536));
    assert_eq!(repeated, function);
}

#[test]
fn scalar_windows_stop_at_stores_calls_traps_and_flag_observers() {
    let call = example(NativeTarget::linux_x64(), [0, 1, 2, 3]).blocks[0].instructions[0].kind;
    for kind in [
        Kind::StoreEncodedScalar,
        call,
        Kind::TrappingInteger {
            form: selected_instructions::TrappingForm::ALL[0],
        },
        Kind::CopyI64,
    ] {
        let mut function = load_fold();
        let barrier = &mut function.blocks[0].instructions[18];
        barrier.kind = kind;
        if kind == Kind::CopyI64 {
            barrier
                .implicit_uses
                .push(register_model::RegisterUnitId(96));
        }
        let original = function.clone();
        assert!(!dag::schedule(
            &mut function,
            &Capacity::scalar(14),
            &mut 65536,
            &mut 65536,
            &mut 8
        ));
        assert_eq!(function, original);
    }
}

#[test]
fn scalar_schedule_keeps_the_last_flag_writer_even_when_ready_first() {
    let mut function = load_fold();
    let flags = register_model::RegisterUnitId(96);
    let rows = &mut function.blocks[0].instructions;
    // The copy is ready after the first load. Moving it before the
    // preceding clobber would change which flags reach the terminator.
    for row in rows.iter_mut() {
        row.clobbers.clear();
    }
    rows[17].clobbers.push(flags);
    rows[18].clobbers.push(flags);
    terminator_instruction_mut(&mut function.blocks[0].terminator)
        .implicit_uses
        .push(flags);
    let original = function.clone();
    assert!(!dag::schedule(
        &mut function,
        &Capacity::scalar(14),
        &mut 65536,
        &mut 65536,
        &mut 8
    ));
    assert_eq!(function, original);
}

#[path = "vector_tests.rs"]
mod vector;

#[test]
fn scalar_schedule_keeps_edge_transfer_argument_defs_as_barriers() {
    let mut function = load_fold();
    // Construct a register `arg_reg` defined at the end of the block (after
    // `v0`'s last use) by an independent `MaterializeI64` that has zero data
    // dependencies on earlier instructions, and pass `arg_reg -> v0` on an
    // outgoing jump edge. Without treating edge-transfer argument definitions
    // as scheduling barriers, `dag::schedule` can reorder `arg_reg` ahead of
    // `v0`'s last use, creating `UnsupportedEdgeTransfer` interference.
    let target_block = function.blocks[0].id;
    let source_block = function.blocks[0].source_block();
    let parameter_register = VirtualRegisterId(0);
    let last_row = function.blocks[0].instructions.last_mut().unwrap();
    let argument_register = last_row.vreg_defs().next().unwrap();
    last_row.kind = Kind::MaterializeI64 {
        value: semantic_vocabulary::IntegerValue::Unsigned(0),
    };
    let def_op = *last_row.operands.last().unwrap();
    last_row.operands = selected_instructions::SelectedOperands::from_slice(&[def_op]);
    let scalar_type = function.virtual_registers[argument_register.0 as usize].scalar_type;
    let jump_instruction =
        selected_instructions::terminator_instruction(&function.blocks[0].terminator).clone();
    function.blocks[0].terminator = selected_instructions::SelectedTerminator::Jump {
        instruction: jump_instruction,
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: Some(semantic_vocabulary::EdgeId::new(236).unwrap()),
            block: target_block,
            source_target: source_block,
            bindings: vec![selected_instructions::SelectedValueBinding {
                semantic: target_vocabulary::ValueBinding {
                    argument: semantic_vocabulary::ValueId::new(1).unwrap(),
                    parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                    scalar_type,
                },
                transport: selected_instructions::SelectedValueTransport::Registers {
                    argument: argument_register,
                    parameter: parameter_register,
                },
            }],
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    let original_last = function.blocks[0].instructions.last().unwrap().kind;
    let _ = dag::schedule(
        &mut function,
        &Capacity::scalar(14),
        &mut 65536,
        &mut 65536,
        &mut 8,
    );
    let arg_def_pos = function.blocks[0]
        .instructions
        .iter()
        .position(|row| row.vreg_defs().any(|v| v == argument_register))
        .unwrap();
    let last_param_use_pos = function.blocks[0]
        .instructions
        .iter()
        .rposition(|row| row.vreg_uses().any(|v| v == parameter_register))
        .unwrap();
    assert_eq!(
        function.blocks[0].instructions[arg_def_pos].kind,
        original_last
    );
    assert!(
        arg_def_pos > last_param_use_pos,
        "edge-transfer arg def ({arg_def_pos}) moved ahead of param use ({last_param_use_pos})"
    );
}
