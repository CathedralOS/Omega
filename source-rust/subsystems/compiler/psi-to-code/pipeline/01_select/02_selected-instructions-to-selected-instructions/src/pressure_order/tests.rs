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
fn long_call_fold_uses_the_pass_budget() {
    let inputs: Vec<_> = (0..256).collect();
    let mut function = example_chain(NativeTarget::linux_x64(), &inputs);
    let budget = OptimizationWorkBudget::new(65_536, 4, 65_536, 4, 1).unwrap();
    let mode = Mode::parse("ready").unwrap();
    assert_eq!(apply(std::slice::from_mut(&mut function), mode, budget), 1);
    assert_eq!(cost(&function).peak, 2);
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
    load_fold_for(NativeTarget::linux_x64(), 18)
}

fn load_fold_for(target: NativeTarget, loads: u32) -> SelectedFunction {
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
    for offset in 0..loads {
        emit(
            Kind::Load64 {
                byte_offset: offset * 8,
            },
            keys.load64.unwrap(),
            &[0],
        );
    }
    let mut accumulator = emit(Kind::CopyI64, keys.copy_i64, &[1]);
    for input in 2..=loads {
        accumulator = emit(Kind::WrappingAddI64, keys.add_i64, &[accumulator, input]);
    }
    let terminal = terminator_instruction_mut(&mut function.blocks[0].terminator);
    terminal.id = SelectedInstructionId(2 * loads);
    terminal.operands[0].virtual_register = VirtualRegisterId(accumulator);
    function
}

// Put the fold between an ordinary preheader and a return block. Its base
// pointer stays live after the last load only because of the back edge.
fn in_loop(mut function: SelectedFunction, target: NativeTarget) -> SelectedFunction {
    use selected_instructions::{SelectedBlockId, SelectedBlockOrigin};
    use semantic_vocabulary::{BlockId, EdgeId};

    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let mut preheader = caller_and_callee(&environment).caller.blocks[0].clone();
    preheader.instructions.clear();
    let mut body = function.blocks[0].clone();
    let mut exit = body.clone();
    exit.instructions.clear();
    exit.id = SelectedBlockId(2);
    exit.origin = SelectedBlockOrigin::Source(BlockId::new(3).unwrap());
    let terminal = terminator_instruction_mut(&mut exit.terminator);
    let result = terminal.operands[0].virtual_register;
    let next = terminal.id.0 + 1;
    let SelectedTerminator::Jump {
        instruction: jump,
        successor,
    } = &mut preheader.terminator
    else {
        unreachable!()
    };
    jump.id = SelectedInstructionId(next);
    body.id = successor.block;
    body.origin = SelectedBlockOrigin::Source(successor.source_target);
    body.instructions.push(instruction(
        SelectedInstructionId(next + 1),
        Kind::CompareI64Zero,
        environment.constraint(keys.compare_i64_zero).unwrap(),
        &[result],
    ));
    let mut when_nonzero = successor.clone();
    when_nonzero.psi_edge = Some(EdgeId::new(102).unwrap());
    let mut when_zero = successor.clone();
    when_zero.block = exit.id;
    when_zero.source_target = exit.source_block();
    when_zero.psi_edge = Some(EdgeId::new(103).unwrap());
    body.terminator = SelectedTerminator::ConditionalBranch {
        instruction: instruction(
            SelectedInstructionId(next + 2),
            Kind::ConditionalBranchNonZero,
            environment.constraint(keys.conditional_branch).unwrap(),
            &[],
        ),
        when_nonzero,
        when_zero,
    };
    function.blocks = vec![preheader, body, exit].into();
    renumber_function(&mut function);
    function
}

#[test]
fn scalar_loop_schedule_counts_the_live_backedge_pointer_on_both_targets() {
    for (target, limit) in [
        (NativeTarget::linux_x64(), 14),
        (NativeTarget::macos_arm64(), 28),
    ] {
        let mut fits = in_loop(load_fold_for(target, limit - 1), target);
        let original = fits.clone();
        assert_eq!(vector::schedule(&mut fits, target, 64), 0);
        assert_eq!(fits, original);

        let mut function = in_loop(load_fold_for(target, limit), target);
        let original = function.clone();
        assert_eq!(vector::schedule(&mut function, target, 64), 1, "{target:?}");
        assert!(cost(&function).peak < cost(&original).peak);
        for (before, after) in original.blocks.iter().zip(function.blocks.iter()) {
            assert_eq!(before.terminator, after.terminator);
        }
        assert!(function.ids_are_positions());
        assert_eq!(vector::schedule(&mut function, target, 64), 0);
    }
}

#[test]
fn window_certificate_rejects_illegal_permutations() {
    use selected_instructions::scratch::StampSet;
    let mut function = load_fold();
    let rows = &mut function.blocks[0].instructions;
    let mut arguments = StampSet::new();
    let order: Vec<_> = (0..rows.len()).collect();
    assert!(certificate::valid_window(rows, &order, &arguments));
    for (left, right) in [(0, 1), (0, 18), (18, 19)] {
        let mut reordered = order.clone();
        reordered.swap(left, right);
        assert!(!certificate::valid_window(rows, &reordered, &arguments));
    }
    let mut duplicate = order.clone();
    duplicate[1] = 0;
    assert!(!certificate::valid_window(rows, &duplicate, &arguments));
    let mut earlier_copy = order.clone();
    earlier_copy.swap(17, 18);
    assert!(certificate::valid_window(rows, &earlier_copy, &arguments));
    arguments.insert(rows[18].vreg_defs().next().unwrap().0);
    assert!(!certificate::valid_window(rows, &earlier_copy, &arguments));
    arguments.clear();
    for row in &mut rows[17..=18] {
        row.clobbers.push(register_model::RegisterUnitId(96));
    }
    assert!(!certificate::valid_window(rows, &earlier_copy, &arguments));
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

#[test]
fn hot_loop_latency_schedule_hoists_critical_chain_without_churning_warm_blocks() {
    use selected_instruction_analyses::{BlockHotness, simd_cost::MicroarchModel};

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let mut base = example(target, [0, 1, 2, 3]);
    base.calls.clear();
    base.virtual_registers.truncate(1);
    base.virtual_registers[0].origin = VirtualRegisterOrigin::EntryParameter {
        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
        parameter_index: 0,
    };
    base.blocks[0].instructions.clear();

    let mut emit = |kind, key, inputs: &[u32]| {
        let position = SelectedInstructionId(base.blocks[0].instructions.len() as u32);
        let result = VirtualRegisterId(base.virtual_registers.len() as u32);
        let operands: Vec<_> = inputs
            .iter()
            .copied()
            .map(VirtualRegisterId)
            .chain([result])
            .collect();
        let mut row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &operands,
        );
        // Keep clobbers empty so the test isolates data-dependency latency ordering.
        row.clobbers.clear();
        let mut register = base.virtual_registers[0].clone();
        register.id = result;
        register.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction: position,
            operand: row.operands.last().unwrap().operand,
        };
        base.virtual_registers.push(register);
        base.blocks[0].instructions.push(row);
        result.0
    };

    // Eight independent 1-cycle adds fill 1+ full Zen 4 dispatch cycles ahead
    // of a 12-cycle critical multiply chain. Hoisting the critical chain into
    // cycle 0 reduces OoO makespan without exceeding the GPR budget.
    let mut non_critical = 0u32;
    for step in 0..8 {
        non_critical = emit(
            Kind::WrappingAddI64Immediate { offset: step + 1 },
            keys.add_i64_immediate,
            &[non_critical],
        );
    }
    let mut critical = 0u32;
    for _ in 0..4 {
        critical = emit(
            Kind::WrappingMultiplyI64Immediate { immediate: 3 },
            keys.multiply_i64_immediate.unwrap(),
            &[critical],
        );
    }
    let final_sum = emit(
        Kind::WrappingAddI64,
        keys.add_i64,
        &[non_critical, critical],
    );
    let term_id = SelectedInstructionId(base.blocks[0].instructions.len() as u32);
    let terminal = terminator_instruction_mut(&mut base.blocks[0].terminator);
    terminal.id = term_id;
    terminal.operands[0].virtual_register = VirtualRegisterId(final_sum);

    // Warm single-block twin must not churn when registers already fit.
    let mut warm = base.clone();
    let warm_hotness = BlockHotness::analyze(&warm, None);
    let warm_capacity = Capacity::scalar_for_model(14, &MicroarchModel::X86_64_ZEN4, warm_hotness);
    assert!(!dag::schedule(
        &mut warm,
        &warm_capacity,
        &mut 65536,
        &mut 65536,
        &mut 8,
    ));
    assert_eq!(warm, base);

    // Hot loop body hoists the critical multiply chain ahead of the non-critical adds.
    let mut hot_loop = in_loop(base, target);
    let first_mul_before = hot_loop.blocks[1]
        .instructions
        .iter()
        .position(|row| matches!(row.kind, Kind::WrappingMultiplyI64Immediate { .. }))
        .unwrap();
    assert_eq!(first_mul_before, 8);
    let hot_hotness = BlockHotness::analyze(&hot_loop, None);
    assert!(hot_hotness.is_hot(1));
    let hot_capacity = Capacity::scalar_for_model(14, &MicroarchModel::X86_64_ZEN4, hot_hotness);
    assert!(dag::schedule(
        &mut hot_loop,
        &hot_capacity,
        &mut 65536,
        &mut 65536,
        &mut 8,
    ));
    let first_mul_after = hot_loop.blocks[1]
        .instructions
        .iter()
        .position(|row| matches!(row.kind, Kind::WrappingMultiplyI64Immediate { .. }))
        .unwrap();
    assert!(
        first_mul_after < first_mul_before,
        "critical multiply chain should dispatch earlier: {first_mul_after} vs {first_mul_before}"
    );
    assert!(cost(&hot_loop).peak <= 14);
}

#[test]
fn microarch_port_schedule_interleaves_skylake_lea_and_shift_without_churning_zen4() {
    use selected_instruction_analyses::BlockHotness;
    use target::MicroarchProfile;

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let mut base = example(target, [0, 1, 2, 3]);
    base.calls.clear();
    base.virtual_registers.truncate(1);
    base.virtual_registers[0].origin = VirtualRegisterOrigin::EntryParameter {
        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
        parameter_index: 0,
    };
    base.blocks[0].instructions.clear();

    let mut emit = |kind, key, inputs: &[u32]| {
        let position = SelectedInstructionId(base.blocks[0].instructions.len() as u32);
        let result = VirtualRegisterId(base.virtual_registers.len() as u32);
        let operands: Vec<_> = inputs
            .iter()
            .copied()
            .map(VirtualRegisterId)
            .chain([result])
            .collect();
        let mut row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &operands,
        );
        row.clobbers.clear();
        let mut register = base.virtual_registers[0].clone();
        register.id = result;
        register.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction: position,
            operand: row.operands.last().unwrap().operand,
        };
        base.virtual_registers.push(register);
        base.blocks[0].instructions.push(row);
        result.0
    };

    // Eight independent 3-operand LEAs (Skylake P1|P5, Zen 4 ALU0|ALU1)
    // followed by eight independent shifts (Skylake P0|P6, Zen 4 ALU0|ALU1).
    let mut lea_results = Vec::new();
    for _ in 0..8 {
        lea_results.push(emit(
            Kind::AddShiftedLeftI64 { shift: 2 },
            keys.add_i64,
            &[0, 0],
        ));
    }
    let mut shift_results = Vec::new();
    for _ in 0..8 {
        shift_results.push(emit(
            Kind::ShiftRightU64Immediate { shift: 3 },
            keys.add_i64_immediate,
            &[0],
        ));
    }
    // Fold all 16 leaves in a symmetric 4-level binary tree so every leaf has
    // identical depth 4. On Zen 4 (where LEA and shift share `alu01`), the last
    // of the 16 `alu01` ops always finishes at cycle 8 -> makespan 12 regardless
    // of order. On Skylake (`p15` LEA vs `p06` shift), interleaving cuts leaf
    // completion from cycle 6 to cycle 4 -> makespan 10 to 8.
    let mut level: Vec<u32> = lea_results.into_iter().chain(shift_results).collect();
    while level.len() > 1 {
        let mut next_level = Vec::with_capacity(level.len() / 2);
        for &[left, right] in level.as_chunks::<2>().0 {
            next_level.push(emit(Kind::BitwiseXorI64, keys.subtract_i64, &[left, right]));
        }
        level = next_level;
    }
    let accumulator = level[0];
    let term_id = SelectedInstructionId(base.blocks[0].instructions.len() as u32);
    let terminal = terminator_instruction_mut(&mut base.blocks[0].terminator);
    terminal.id = term_id;
    terminal.operands[0].virtual_register = VirtualRegisterId(accumulator);
    let looped = in_loop(base, target);

    // On Skylake (`p15` LEA vs `p06` shift), interleaving cuts port stalls.
    let mut skylake_fn = looped.clone();
    let hotness = BlockHotness::analyze(&skylake_fn, None);
    let skylake_cap = Capacity::scalar_for_model(
        24,
        selected_instruction_analyses::simd_cost::MicroarchModel::for_microarch(
            MicroarchProfile::X86_64Skylake,
        ),
        hotness.clone(),
    );
    assert!(dag::schedule(
        &mut skylake_fn,
        &skylake_cap,
        &mut 65536,
        &mut 65536,
        &mut 8,
    ));
    let first_shift_skylake = skylake_fn.blocks[1]
        .instructions
        .iter()
        .position(|row| matches!(row.kind, Kind::ShiftRightU64Immediate { .. }))
        .unwrap();
    assert!(
        first_shift_skylake < 4,
        "Skylake should interleave P0|P6 shifts with P1|P5 LEAs; first shift at {first_shift_skylake}"
    );

    // On Zen 4 (both LEA and shift share `alu01`), makespan is unchanged so
    // the scheduler must not churn.
    let mut zen4_fn = looped.clone();
    let zen4_cap = Capacity::scalar_for_model(
        24,
        selected_instruction_analyses::simd_cost::MicroarchModel::for_microarch(
            MicroarchProfile::X86_64Zen4,
        ),
        hotness.clone(),
    );
    assert!(!dag::schedule(
        &mut zen4_fn,
        &zen4_cap,
        &mut 65536,
        &mut 65536,
        &mut 8,
    ));
    assert_eq!(zen4_fn, looped);

    // Tight register budget (only 3 GPRs): latency scheduling must not exceed
    // the budget even when interleaving would save cycles.
    let mut tight_fn = looped;
    let tight_cap = Capacity::scalar_for_model(
        3,
        selected_instruction_analyses::simd_cost::MicroarchModel::for_microarch(
            MicroarchProfile::X86_64Skylake,
        ),
        hotness,
    );
    let _ = dag::schedule(&mut tight_fn, &tight_cap, &mut 65536, &mut 65536, &mut 8);
    assert!(
        cost(&tight_fn).peak <= cost(&skylake_fn).peak,
        "tight budget must never increase peak live registers beyond the unconstrained schedule"
    );
}

#[test]
fn three_operand_pure_ops_are_movable_and_pass_window_certificate() {
    let target = NativeTarget::macos_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let madd_key = keys.multiply_add_i64.expect("AArch64 has MultiplyAddI64");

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
        let mut row = instruction(
            position,
            kind,
            environment.constraint(key).unwrap(),
            &operands,
        );
        row.clobbers.clear();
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

    // Build 12 loads feeding 4 three-operand `MultiplyAddI64` instructions so
    // peak pressure exceeds a tight 6-GPR budget until loads and MADDs interleave.
    let mut loaded = Vec::new();
    for offset in 0..12 {
        loaded.push(emit(
            Kind::Load64 {
                byte_offset: offset * 8,
            },
            keys.load64.unwrap(),
            &[0],
        ));
    }
    let mut acc = emit(
        Kind::MultiplyAddI64,
        madd_key,
        &[loaded[0], loaded[1], loaded[2]],
    );
    for group in 1..4 {
        let base = group * 3;
        let term = emit(
            Kind::MultiplyAddI64,
            madd_key,
            &[loaded[base], loaded[base + 1], loaded[base + 2]],
        );
        acc = emit(Kind::WrappingAddI64, keys.add_i64, &[acc, term]);
    }
    let term_id = SelectedInstructionId(function.blocks[0].instructions.len() as u32);
    let terminal = terminator_instruction_mut(&mut function.blocks[0].terminator);
    terminal.id = term_id;
    terminal.operands[0].virtual_register = VirtualRegisterId(acc);

    assert!(
        function.blocks[0].instructions.iter().all(dag::movable),
        "all loads, 3-operand MultiplyAddI64, and WrappingAddI64 rows must be movable"
    );
    let peak_before = cost(&function).peak;
    assert!(peak_before > 8);
    assert!(dag::schedule(
        &mut function,
        &Capacity::scalar(8),
        &mut 65536,
        &mut 65536,
        &mut 8,
    ));
    assert!(
        cost(&function).peak < peak_before,
        "3-operand MADD scheduling should reduce peak live GPRs: {} vs {peak_before}",
        cost(&function).peak
    );
}
